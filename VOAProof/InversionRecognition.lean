import MoonDouble
import PullTwist
import OptimalRoute

/-! For an order-two quiet successor, the only outstanding input is
a statement purely about modules of the *source*. The extension
products and the changes of representatives are handled here. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}
open VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.LatticeTwisted Canonical
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def InversionUnique : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule leechTheta 2 M),
    (∀ S : Submodule ℂ M, (∀ u k x, x ∈ S → T.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤) →
    (∃ a : ℕ, 0 < a ∧ T.weight ((a:ℂ)/2) ≠ ⊥ ∧
      ∀ w, T.weight w ≠ ⊥ → ∃ d : ℕ, w = (a:ℂ)/2 + (d:ℂ)/2) →
    ∃ f : M ≃ₗ[ℂ] Tw,
      (∀ u k x, f (T.YM u k x) = leechTwistedModule.YM u k (f x)) ∧
      (∀ w, (T.weight w).map f.toLinearMap = leechTwistedModule.weight w)

theorem align (i : Inclusion V leechVOA) (bij : Function.Bijective i.f)
    (e : ExtendsFixed g W) (ord : orderOf g = 2) (q : W.grading 1 = ⊥) :
    ∃ j : Inclusion leechVOA V, Function.Bijective j.f ∧
      ∀ x, g (j.f x) = j.f (leechTheta x) := by
  obtain ⟨u,hu⟩ := inversion_forced (e.comp (i.backFixed bij g))
    ((i.push_order bij g).trans ord) q
  let k : Inclusion leechVOA leechVOA :=
    ⟨u.toLinearEquiv.toLinearMap,u.toLinearEquiv.injective,⟨u.map_vacuum,u.map_smul'⟩,u.map_omega⟩
  let j := (i.inverse bij).comp k
  have eq (x) : i.f (j.f x) = u x := (LinearEquiv.ofBijective i.f bij).apply_symm_apply _
  refine ⟨j,(i.inverse_bijective bij).comp u.toLinearEquiv.bijective,fun x => i.inj ?_⟩
  rw [← i.push_apply bij,eq,hu,eq]

theorem extension_data (unique : InversionUnique)
    (i : Inclusion V leechVOA) (bij : Function.Bijective i.f)
    (e : ExtendsFixed g W) (cy : Cyclic 2 e) (q : W.grading 1 = ⊥) :
    ∃ z : Aut W, (∀ x, z x = x ↔ x ∈ LinearMap.range e.f) ∧ Nonempty (MoonData z) := by
  obtain ⟨_,ord,z,ξ,prim,oz,even,sector⟩ := cy
  obtain ⟨j,bj,hj⟩ := align i bij e ord q
  have s := sector 1 (by decide) (by decide)
  rw [pow_one,prim.eq_neg_one_of_two_right] at s
  unfold Sector at s
  simp only [Nat.cast_ofNat] at s
  obtain ⟨M,add,modC,T,p,simple,wt,act,sign,inj,_,_,sel⟩ := s
  let R := pull j hj T
  have ir : ∀ S : Submodule ℂ M, (∀ u k x, x ∈ S → R.YM u k x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S closed
    apply simple
    intro u k x hx
    obtain ⟨v,rfl⟩ := bj.2 u
    exact closed v k x hx
  obtain ⟨f,hf,hw⟩ := unique R ir wt
  have ran : LinearMap.range p = ⨆ n : ℤ, R.weight (n:ℂ) := sel.1 (by decide)
  let r := restrict j hj
  let a := e.comp r
  have fixed_eq (x) : z x = x ↔ x ∈ LinearMap.range a.f := by
    rw [even]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := restrict_surj j hj bj u
      exact ⟨v,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨r.f u,rfl⟩
  have range : LinearMap.range (f.toLinearMap.comp p) = TP := by
    rw [LinearMap.range_comp,ran,Submodule.map_iSup,← Twist.integral_part]
    exact iSup_congr (fun n => hw _)
  have sign' (x) : f (p (z x)) = -f (p x) := by rw [sign,neg_one_smul,map_neg]
  have inj' (x) (odd : z x = -x) (zero : f (p x) = 0) : x = 0 :=
    inj x (by rw [neg_one_smul,odd]) (f.injective (zero.trans (map_zero _).symm))
  have act' (u n x) : f (p (W.smul (a.f u) n x)) =
      leechTwistedModule.YM u.val (2*n) (f (p x)) := by
    change f (p (W.smul (e.f ((restrict j hj).f u)) n x)) = _
    rw [act,restrict_val]
    exact hf _ _ _
  let D : MoonData z := ⟨a,oz,fixed_eq,f.toLinearMap.comp p,range,sign',inj',act'⟩
  exact ⟨z,even,⟨D⟩⟩

theorem identify_extension (unique : InversionUnique)
    (i : Inclusion V leechVOA) (bij : Function.Bijective i.f)
    (e : ExtendsFixed g W) (cy : Cyclic 2 e) (q : W.grading 1 = ⊥)
    (sr : StronglyRational W) :
    ∃ a : Inclusion W VnatVOA, Function.Bijective a.f := by
  obtain ⟨_,_,⟨D⟩⟩ := extension_data unique i bij e cy q
  exact D.identifies sr

theorem inversion_neighbor (unique : InversionUnique) {y} (s : Edge leechPoint 2 y)
    (q : Quiet y) : y = moonPoint := by
  obtain ⟨X,Y,_,hy,hx,rfl,g,e,cy⟩ := s
  obtain ⟨i,bij⟩ := (same (X := X) (Y := pack leechVOA)).mp hx
  exact (same (X := Y) (Y := pack VnatVOA)).mpr
    (identify_extension unique i bij e cy (quiet_iff.mp q) hy.2.1)

theorem shortest_endpoint (unique : InversionUnique) {a x y}
    (s : Edge (startAt 3) a x) (t : Edge x 2 y) (fin : FinSym y) : y = moonPoint :=
  inversion_neighbor unique ((middle_leech s t fin) ▸ t) (quiet_of_finite t.members.2 fin)

#print axioms extension_data
#print axioms inversion_neighbor
#print axioms shortest_endpoint
#check shortest_endpoint
end MonsterRoute.DoubleCover
