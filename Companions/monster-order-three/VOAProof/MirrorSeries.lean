import MirrorDiagonal

/-! Bilinear Cauchy products of two lower-truncated fields. The
argument only uses finite sums in every coefficient. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing
set_option maxHeartbeats 850000
variable {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

def Bound (r : ℤ → P) := ∃ a, ∀ i, i < a → r i = 0

omit [Module ℂ P] in
theorem Bound.add {r s : ℤ → P} (a : Bound r) (b : Bound s) : Bound (fun i => r i+s i) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨min p q,fun i l => by dsimp only;rw [h i (lt_min_iff.mp l).1,k i (lt_min_iff.mp l).2,add_zero]⟩

theorem finite {r : ℤ → P} {s : ℤ → Q} (lr : Bound r) (ls : Bound s) (m : ℤ) :
    Function.HasFiniteSupport (fun i => r i ⊗ₜ[ℂ] s (m-i)) := by
  obtain ⟨a,h⟩ := lr
  obtain ⟨b,k⟩ := ls
  apply (Set.finite_Icc a (m-b)).subset
  intro i hi
  by_contra e
  simp only [Set.mem_Icc] at e
  rcases lt_or_ge i a with p|p
  · exact hi (by simp [h i p])
  exact hi (by simp [k _ (by omega : m-i < b)])

theorem bounded {r : ℤ → P} {s : ℤ → Q} (lr : Bound r) (ls : Bound s) :
    Bound (tensorCoeff r s) := by
  obtain ⟨a,h⟩ := lr
  obtain ⟨b,k⟩ := ls
  refine ⟨a+b,fun m t => finsum_eq_zero_of_forall_eq_zero fun i => ?_⟩
  rcases lt_or_ge i a with p|p
  · simp [h i p]
  simp [k _ (by omega : m-i < b)]

theorem add_left {r u : ℤ → P} {s : ℤ → Q} (lr : Bound r) (lu : Bound u) (ls : Bound s) (k) :
    tensorCoeff (fun i => r i + u i) s k = tensorCoeff r s k + tensorCoeff u s k := by
  unfold tensorCoeff
  rw [← finsum_add_distrib (finite lr ls k) (finite lu ls k)]
  exact finsum_congr fun i => add_tmul _ _ _

theorem add_right {r : ℤ → P} {s t : ℤ → Q} (lr : Bound r) (ls : Bound s) (lt : Bound t) (k) :
    tensorCoeff r (fun i => s i + t i) k = tensorCoeff r s k + tensorCoeff r t k := by
  unfold tensorCoeff
  rw [← finsum_add_distrib (finite lr ls k) (finite lr lt k)]
  exact finsum_congr fun i => tmul_add _ _ _

theorem scale_left (r : ℤ → P) (s : ℤ → Q) (c : ℂ) (k) :
    tensorCoeff (fun i => c • r i) s k = c • tensorCoeff r s k := by
  unfold tensorCoeff
  rw [smul_finsum]
  exact finsum_congr fun i => (TensorProduct.smul_tmul' _ _ _).symm

theorem scale_right (r : ℤ → P) (s : ℤ → Q) (c : ℂ) (k) :
    tensorCoeff r (fun i => c • s i) k = c • tensorCoeff r s k := by
  unfold tensorCoeff
  rw [smul_finsum]
  exact finsum_congr fun i => TensorProduct.tmul_smul _ _ _

/-- If the first factor's powers are i-p and the second's j+p,
the two derivative weights add to the integer i+j. -/
theorem derivative {r u : ℤ → P} {s v : ℤ → Q} (lu : Bound u) (lr : Bound r)
    (ls : Bound s) (lv : Bound v) (p : ℂ)
    (left : ∀ i, u i = ((i:ℂ)+1-p) • r (i+1))
    (right : ∀ i, v i = ((i:ℂ)+1+p) • s (i+1)) (k : ℤ) :
    tensorCoeff u s k + tensorCoeff r v k = ((k:ℂ)+1) • tensorCoeff r s (k+1) := by
  let e := Equiv.subRight (1:ℤ)
  have fin : Function.HasFiniteSupport (fun i => u (e i) ⊗ₜ[ℂ] s (k-e i)) :=
    (finite lu ls k).preimage e.injective.injOn
  unfold tensorCoeff
  rw [← finsum_comp_equiv e,← finsum_add_distrib fin (finite lr lv k),smul_finsum]
  refine finsum_congr fun i => ?_
  change u (i-1) ⊗ₜ[ℂ] s (k-(i-1)) + _ = _
  rw [left,right,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    show i-1+1=i by ring,show k-(i-1)=k+1-i by ring,show k-i+1=k+1-i by ring]
  push_cast
  module

theorem first (r : ℤ → P) (s : ℤ → Q)
    (a : ∀ i, i < 0 → r i = 0) (b : ∀ i, i < 0 → s i = 0) :
    tensorCoeff r s 0 = r 0 ⊗ₜ[ℂ] s 0 ∧ ∀ k, k < 0 → tensorCoeff r s k = 0 := by
  constructor
  · rw [tensorCoeff,finsum_eq_single _ (0:ℤ),sub_zero]
    intro i n
    rcases lt_or_ge i 0 with t|t
    · simp [a i t]
    rw [b _ (by omega)]
    simp
  intro k h
  exact finsum_eq_zero_of_forall_eq_zero fun i => by
    rcases lt_or_ge i 0 with t|t
    · simp [a i t]
    simp [b _ (by omega : k-i < 0)]

#print axioms derivative
end MonsterRoute.Reflection.Single.Series
end
