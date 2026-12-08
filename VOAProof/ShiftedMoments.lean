import HeatProfile

/-! Scaled moments of a shifted geometric series. The leading constant
does not depend on the shift. Lower moments vanish on the same scale. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

def poly (b : ℝ) (k d : ℕ) (x : ℝ) :=
  ∑ j ∈ range (d+1), ((Nat.stirlingSecond d j : ℝ) * j.factorial) * atom b k j x

def moment (b : ℝ) (k p : ℕ) (x : ℝ) :=
  ∑ d ∈ range (p+1), ((p.choose d : ℝ) * b^(p-d)) * poly b k d x

variable {b x : ℝ} {k d p : ℕ}

theorem poly_profile (hb : 0 < b) (le : d ≤ k) :
    Profile (poly b k d) (if d = k then (k.factorial:ℝ) else 0) := by
  have h := Profile.sum (range (d+1)) (fun j hj =>
    (atom_profile hb (show j ≤ k by have := mem_range.mp hj; omega)).scale
      ((Nat.stirlingSecond d j : ℝ) * j.factorial))
  by_cases e : d = k
  · subst d
    simpa [poly,mul_ite,Nat.stirlingSecond_self] using! h
  have lt : d+1 ≤ k := by omega
  simpa [poly,mul_ite,e,Nat.not_lt.mpr lt] using! h

theorem moment_profile (hb : 0 < b) (le : p ≤ k) :
    Profile (moment b k p) (if p = k then (k.factorial:ℝ) else 0) := by
  have h := Profile.sum (range (p+1)) (fun j hj =>
    (poly_profile hb (show j ≤ k by have := mem_range.mp hj; omega)).scale
      ((p.choose j : ℝ) * b^(p-j)))
  by_cases e : p = k
  · subst p
    simpa [moment,mul_ite] using! h
  have lt : p+1 ≤ k := by omega
  simpa [moment,mul_ite,e,Nat.not_lt.mpr lt] using! h

theorem poly_sum (hx : 0 < x) (b : ℝ) (k d : ℕ) :
    HasSum (fun n : ℕ => x^(k+1) * Real.exp (-(b*x)) * ((n:ℝ)^d * Real.exp (-x)^n))
      (poly b k d x) := by
  have h : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact sub_pos.mp (gap_pos hx)
  have t := (hasSum_pow_mul_geometric_of_norm_lt_one d h).mul_left
    (x^(k+1) * Real.exp (-(b*x)))
  rw [Finset.mul_sum] at t
  convert t using 1
  unfold poly atom
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem moment_sum (hx : 0 < x) (b : ℝ) (k p : ℕ) :
    HasSum (fun n : ℕ => x^(k+1) * ((n:ℝ)+b)^p * Real.exp (-(((n:ℝ)+b)*x)))
      (moment b k p x) := by
  have h := hasSum_sum (s := range (p+1)) (fun d _ =>
    (poly_sum hx b k d).mul_left ((p.choose d : ℝ) * b^(p-d)))
  refine h.congr_fun (fun n => ?_)
  rw [add_pow,Finset.mul_sum,Finset.sum_mul,show -(((n:ℝ)+b)*x) = -(b*x)+(n:ℝ)*(-x) by ring,
    Real.exp_add,Real.exp_nat_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms moment_profile
#print axioms moment_sum
end MonsterRoute.Heat
