import MirrorTable

/-! No nonvanishing assumption on any tensor product is required.
For a pair of opposite rows it suffices that both separate arrows
be nonzero operators. Their lowest surviving coefficients multiply. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Channels Crossing Canonical.Subdivision
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 11000
set_option backward.isDefEq.respectTransparency false

private theorem sampled_live {A : Type} [AddCommGroup A] [Module ℂ A]
    {U : VertexOperatorAlgebra A} {P Q R : LWModule U}
    {I : IntertwiningModes P.carrier Q.carrier R.carrier}
    (i : IsIntertwiningOperator P.isMod Q.isMod R.isMod I) (p : ℂ)
    (h : ∃ d : ℤ, p = P.h+Q.h-R.h+d) (live : I ≠ 0) :
    ∃ u v k, (shifted i p).atPower k u v ≠ 0 := by
  by_contra! e
  apply live
  funext a
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change I a u v = 0
  by_cases z : a ∈ Set.range (fun k : ℤ => P.h+Q.h-R.h-k-1)
  · obtain ⟨k,rfl⟩ := z
    obtain ⟨d,t⟩ := h
    have eq : p-((d+k:ℤ):ℂ)-1 = P.h+Q.h-R.h-k-1 := by rw [t,Int.cast_add];ring
    dsimp only;rw [← eq]
    exact e u v (d+k)
  exact weight_coset i a z u v

variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (D : Packet (family (U := U) L 0) A) (F : Table (U := U) L 0)

def Opposites : Prop :=
  ∀ i, let e := F (-i) i 0 (neg_add_cancel i)
       e.I ≠ 0 ∧ e.J ≠ 0

theorem returns (h : Opposites F) (i : ZMod n) :
    ∃ u v k, (blocks D).In (-i) u ∧ (blocks D).In i v ∧ action D D (listFields F) u k v ≠ 0 := by
  let e := F (-i) i 0 (neg_add_cancel i)
  obtain ⟨u,v,a,ha⟩ := sampled_live e.first e.p e.shift (h i).1
  obtain ⟨b,c,d,hd⟩ := sampled_live e.second (-e.p) e.other (h i).2
  obtain ⟨k,hk⟩ := tensor_live _ _ ((shifted e.first e.p).cut u v)
    ((shifted e.second (-e.p)).cut b c) ⟨a,ha⟩ ⟨d,hd⟩
  refine ⟨D.inc (-i) (u ⊗ₜ[ℂ] b), D.inc i (v ⊗ₜ[ℂ] c),-k-1,
    (in_range D).mpr ⟨_,rfl⟩,(in_range D).mpr ⟨_,rfl⟩,?_⟩
  change power D D (listFields F) (-(-k-1)-1) _ _ ≠ 0
  erw [show -(-k-1)-1=k by omega,specified D D _ _ _ 0 (neg_add_cancel i),list_output,
    Edge.field,Field.pure]
  intro z
  have q := congrArg (D.proj 0) z
  rw [D.same,map_zero] at q
  exact hk q

#print axioms returns
end MonsterRoute.Reflection.Single.Series
end
