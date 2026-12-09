import MirrorProduct
import MirrorAnalytic

/-! Assemble finite lists of tensor fields without identifying any
of the underlying first-factor carriers. A specified output equality
allows the same coefficient formula in either association order. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n]
    (V : ZMod n → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

abbrev Piece (i : ZMod n) := V i ⊗[ℂ] Lattice.Lat n
abbrev Space := ∀ i, Piece V i

def packet : Packet V (Space V) where
  inc := fun i => LinearMap.single ℂ (Piece V) i
  proj := fun i => LinearMap.proj i
  same := fun i x => by simp
  other := fun i j e x => by simp [e]
  total := by
    refine eq_top_iff.mpr fun x _ => ?_
    have e : ∑ i, LinearMap.single ℂ (Piece V) i (x i) = x := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ ne;simp [ne.symm]
      · simp
    rw [← e]
    exact Submodule.sum_mem _ (fun i _ => Submodule.mem_iSup_of_mem i (show LinearMap.single ℂ (Piece V) i (x i) ∈ LinearMap.range (LinearMap.single ℂ (Piece V) i) from ⟨_,rfl⟩))

variable {V} {W : ZMod n → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (D : Packet V A) (R : Packet W M)

def blocks : Fractional.Column.Blocks (ZMod n) A where
  p i := (D.inc i).comp (D.proj i)
  total := Crossing.total D
  same := by intro i x;simp [D.same]
  other := by intro i j e x;simp [D.other i j e]

theorem in_range {i : ZMod n} {x} : (blocks D).In i x ↔ x ∈ LinearMap.range (D.inc i) := by
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨y,rfl⟩
  exact congrArg (D.inc i) (D.same i y)

abbrev ListFields (V W : ZMod n → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] :=
  ∀ i j, Field (Piece V i) (Piece W j) (Piece W (i+j))

variable (G : ListFields V W)

def output (i j l) (e : i+j=l) : Field (Piece V i) (Piece W j) (Piece W l) :=
  e ▸ G i j

def power (k : ℤ) : A →ₗ[ℂ] M →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ
    (fun u x => ∑ i, ∑ j, R.inc (i+j) ((G i j).atPower k (D.proj i u) (R.proj j x)))
    (by intros;simp [Finset.sum_add_distrib])
    (by intros;simp [Finset.smul_sum])
    (by intros;simp [Finset.sum_add_distrib])
    (by intros;simp [Finset.smul_sum])

theorem on_pair (i j u x k) :
    power D R G k (D.inc i u) (R.inc j x) = R.inc (i+j) ((G i j).atPower k u x) := by
  rw [power,LinearMap.mk₂_apply,Finset.sum_eq_single i,Finset.sum_eq_single j,D.same,R.same]
  · intro l _ ne
    simp [R.other l j ne]
  · simp
  · intro l _ ne
    simp [D.other l i ne]
  · simp

theorem specified (i j l) (e : i+j=l) (u x k) :
    power D R G k (D.inc i u) (R.inc j x) = R.inc l ((output G i j l e).atPower k u x) := by
  subst l
  exact on_pair D R G i j u x k

theorem bound (u x) : Bound (fun k => power D R G k u x) := by
  refine D.by_tensor (fun v => Bound (fun k => power D R G k v x))
    ⟨0,fun _ _ => by simp⟩
    (fun _ _ a b => by simpa only [map_add,LinearMap.add_apply] using a.add b) ?_ u
  intro i v t
  refine R.by_tensor (fun y => Bound (fun k => power D R G k (D.inc i (v ⊗ₜ[ℂ] t)) y))
    ⟨0,fun _ _ => by simp⟩ (fun _ _ a b => by simpa only [map_add] using a.add b) ?_ x
  intro j w s
  obtain ⟨m,h⟩ := (G i j).cut (v ⊗ₜ[ℂ] t) (w ⊗ₜ[ℂ] s)
  exact ⟨m,fun k e => by have z := h k e;dsimp only at z ⊢;rw [on_pair,z,map_zero]⟩

def fields : A →ₗ[ℂ] FormalDist (End ℂ M) where
  toFun u k := power D R G k u
  map_add' := by intro u v;apply FormalDist.ext;intro k;exact map_add _ u v
  map_smul' := by intro c u;apply FormalDist.ext;intro k;exact map_smul _ c u

def action : A →ₗ[ℂ] ℤ → End ℂ M where
  toFun u k := power D R G (-k-1) u
  map_add' := by intro u v;funext k;exact map_add _ u v
  map_smul' := by intro c u;funext k;exact map_smul _ c u

theorem cut : Channels.Truncated (action D R G) := by
  intro u x
  obtain ⟨m,h⟩ := bound D R G u x
  exact ⟨-m,fun k t => h (-k-1) (by omega)⟩

theorem shifts (i j u x) (a : (blocks D).In i u) (b : (blocks R).In j x) (k : ℤ) :
    (blocks R).In (i+j) (fields D R G u k x) := by
  obtain ⟨v,rfl⟩ := (in_range D).mp a
  obtain ⟨y,rfl⟩ := (in_range R).mp b
  exact (in_range R).mpr ⟨_,(on_pair D R G i j v y k).symm⟩

#print axioms packet
#print axioms cut
#print axioms shifts
end MonsterRoute.Reflection.Single.Series
end
