import VOA.Modularity.SqWeightSpanning
import VOA.Modularity.SqModeWeight

/-! Leading components for the square-bracket grading. The filtered
spanning result uses the triangular eigenvector construction of LeanVOA. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

open Classical in
def diagonal (f : ℂ → ℂ) : End ℂ A :=
  (DirectSum.toModule ℂ ℂ A (fun z => f z • (sqWeightSpace V z).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (sqWeightSpace V))
      (sqWeightSpace_isInternal V)).symm.toLinearMap

theorem diag_on (f : ℂ → ℂ) {z u} (h : u ∈ sqWeightSpace V z) :
    diagonal V f u = f z • u := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap (sqWeightSpace V))
    (sqWeightSpace_isInternal V)
  let y := DirectSum.lof ℂ ℂ (fun j => ↥(sqWeightSpace V j)) z ⟨u,h⟩
  have eq : b y = u := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℂ A (fun j => f j • (sqWeightSpace V j).subtype) (b.symm u) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  rfl

open Classical in
def headAt (d : ℤ) : End ℂ A := diagonal V (fun z => if z = d then 1 else 0)

theorem head_on {d i : ℤ} {u} (h : u ∈ sqWeightSpace V (i:ℂ)) :
    headAt V d u = if i = d then u else 0 := by
  by_cases e : i = d <;> simp [headAt,diag_on V _ h,e]

theorem lift_square {d : ℤ} (hd : 0 ≤ d) {u} (hu : u ∈ V.grading d) :
    ∃ y ∈ gradeLE V (d-1), u-y ∈ sqWeightSpace V (d:ℂ) := by
  obtain ⟨y,hy,e⟩ := sub_smul_surj V d d.toNat _ (by
    rw [Int.toNat_of_nonneg hd]
    exact Lsq_zero_sub_smul_mem_gradeLE V hu) (by omega)
  rw [Int.toNat_of_nonneg hd] at hy
  refine ⟨y,hy,?_⟩
  rw [mem_sqWeightSpace_iff,map_sub,smul_sub]
  linear_combination (norm := abel) -e

theorem square_span (S : Submodule ℂ A) (d : ℤ)
    (step : ∀ i : ℤ, 0 ≤ i → i ≤ d → ∀ x ∈ sqWeightSpace V (i:ℂ), x ∈ gradeLE V i → x ∈ S) :
    gradeLE V d ≤ S := by
  suffices ∀ n : ℕ, (n:ℤ)-1 ≤ d → gradeLE V ((n:ℤ)-1) ≤ S by
    by_cases neg : d < 0
    · rw [gradeLE_eq_bot V neg]; exact bot_le
    simpa [Int.toNat_of_nonneg (show 0 ≤ d+1 by omega)] using this (d+1).toNat (by omega)
  intro n
  induction n with
  | zero => intro; rw [gradeLE_eq_bot V (by norm_num)]; exact bot_le
  | succ n ih =>
    intro le
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega,gradeLE_split]
    have lower := ih (by omega)
    refine sup_le (fun u hu => ?_) lower
    obtain ⟨y,hy,hs⟩ := lift_square V (by omega) hu
    have h := step n (by omega) (by omega) _ hs ((gradeLE V n).sub_mem
      (mem_gradeLE_of_mem_grading V le_rfl hu) (gradeLE_mono V (by omega) hy))
    simpa using S.add_mem h (lower hy)

theorem head_lower {d i : ℤ} (lt : i < d) {u} (hu : u ∈ gradeLE V i) : headAt V d u = 0 := by
  refine square_span V (LinearMap.ker (headAt V d)) i ?_ hu
  intro j _ le x hx _
  rw [LinearMap.mem_ker,head_on V hx,ite_eq_right (by omega)]

theorem head_diff {d : ℤ} (hd : 0 ≤ d) {u} (hu : u ∈ V.grading d) :
    u - headAt V d u ∈ gradeLE V (d-1) := by
  obtain ⟨y,hy,hs⟩ := lift_square V hd hu
  have e := head_on V (d := d) hs
  rw [map_sub,head_lower V (by omega) hy,sub_zero,ite_eq_left rfl] at e
  rwa [e,sub_sub_cancel]

#print axioms square_span
#print axioms head_diff
end MonsterRoute.Heat
