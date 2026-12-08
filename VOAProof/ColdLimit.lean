import InitialRatio
import Mathlib.Analysis.Normed.Group.Tannery

/-! Read a leading coefficient along any nonzero sequence of nomes
approaching zero. Only convergence at one nonzero nome is needed. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset PowerSeries
set_option maxHeartbeats 850000

theorem shifted_term {q a : ℂ} (nz : q ≠ 0) {i k : ℕ} (le : k ≤ i) :
    a*q^i/q^k = a*q^(i-k) := by
  apply (div_eq_iff (pow_ne_zero k nz)).mpr
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem leading_limit {ι : Type} {l : Filter ι} {q : ι → ℂ} (zero : Tendsto q l (𝓝 0))
    (nz : ∀ i, q i ≠ 0) {r b : ℂ} (rn : r ≠ 0) {f : Series} (ref : reads r f b)
    {a : ι → ℂ} (read : ∀ i, reads (q i) f (a i)) {k : ℕ}
    (low : ∀ j < k, coeff j f = 0) :
    Tendsto (fun i => a i / (q i)^k) l (𝓝 (coeff k f)) := by
  let F (i : ι) (j : ℕ) := coeff j f * q i ^ j / q i ^ k
  let G (j : ℕ) := if j = k then coeff k f else 0
  have sum : ∀ i, (∑' j, F i j) = a i / q i ^ k := fun i =>
    ((show HasSum _ _ from read i).div_const _).tsum_eq
  have lim : (∑' j, G j) = coeff k f := by simp [G]
  simp_rw [← sum]
  rw [← lim]
  have s : Summable (fun j => ‖coeff j f * r ^ j / r ^ k‖) :=
    ((show HasSum _ _ from ref).div_const _).summable.norm
  apply tendsto_tsum_of_dominated_convergence s
  · intro j
    by_cases h : j < k
    · simp [F,G,low j h,h.ne]
      exact tendsto_const_nhds
    have t := (zero.pow (j-k)).const_mul (coeff j f)
    simp only [F,shifted_term (nz _) (Nat.le_of_not_gt h)]
    by_cases e : j = k
    · subst j
      simpa [G] using t
    simpa [G,e,zero_pow (show j-k ≠ 0 by omega)] using t
  · filter_upwards [zero.norm.eventually (gt_mem_nhds (by simpa using norm_pos_iff.mpr rn :
        ‖(0:ℂ)‖ < ‖r‖))] with i hi
    intro j
    by_cases h : j < k
    · simp [F,low j h]
    have le := Nat.le_of_not_gt h
    simp only [F,shifted_term (nz _) le,shifted_term rn le,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hi) _) (norm_nonneg _)

#print axioms leading_limit
end MonsterRoute.Heat
