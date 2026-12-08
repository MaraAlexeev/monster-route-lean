import DiskSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Read a ratio through the first nonzero coefficient of its
denominator. The same test works modulo the next power of X. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries

def initial (f : Series) := f.order.toNat

theorem first_mul {d : Series} (f : Series) :
    coeff (initial d) (d*f) = coeff (initial d) d * constantCoeff f := by
  rw [coeff_mul,Finset.sum_eq_single (initial d,0)]
  · simp only [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ h ne
    have e : i+j = initial d := Finset.mem_antidiagonal.mp h
    have lt : i < initial d := by
      by_contra bad
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact (congrArg (fun z => z * coeff j f) (coeff_of_lt_order_toNat (φ := d) i lt)).trans (zero_mul _)
  · simp

theorem divide_cross {d c z v : Series} (unit : constantCoeff v ≠ 0)
    (cross : d*z = c*v) : ∃ f : Series, c = d*f ∧ constantCoeff f = constantCoeff z / constantCoeff v := by
  obtain ⟨a,eq⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr unit)
  subst v
  refine ⟨z*↑(a⁻¹),?_,?_⟩
  · rw [← mul_assoc,cross,mul_assoc,Units.mul_inv,mul_one]
  · apply (eq_div_iff unit).mpr
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one]

def reading (d c : Series) := coeff (initial d) c / coeff (initial d) d

theorem read_cross {d c z v : Series} (nz : d ≠ 0) (unit : constantCoeff v ≠ 0)
    (cross : d*z = c*v) : reading d c = constantCoeff z / constantCoeff v := by
  obtain ⟨f,rfl,h⟩ := divide_cross unit cross
  rw [reading,first_mul,← h,initial,mul_div_cancel_left₀ _ (coeff_order nz)]

def through (n : ℕ) := Ideal.span ({X^(n+1)} : Set Series)

theorem read_truncated {d c z v : Series} (nz : d ≠ 0) (unit : constantCoeff v ≠ 0)
    (cross : d*z = c*v) {u w : Series}
    (approx : d*u - c*w ∈ through (initial d)) :
    constantCoeff u = reading d c * constantCoeff w := by
  rw [read_cross nz unit cross]
  obtain ⟨f,rfl,h⟩ := divide_cross unit cross
  rw [← h]
  rw [mul_assoc,← mul_sub,through,Ideal.mem_span_singleton,X_pow_dvd_iff] at approx
  have e := approx (initial d) (Nat.lt_succ_self _)
  rw [first_mul,map_sub,map_mul] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (coeff_order nz))

#print axioms read_truncated
end MonsterRoute.Heat
