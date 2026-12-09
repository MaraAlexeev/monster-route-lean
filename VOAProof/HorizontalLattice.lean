import TorsionLattice
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! Sum first along horizontal lines in the actual Weierstrass series.
The subtractions stay inside the outer sum. The central line can be
left unevaluated when the torsion point is horizontal. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex

def stripSum (y : ℂ) := ∑' n : ℤ, 1 / (y+n)^2

theorem strip_hasSum (y : ℂ) : HasSum (fun n : ℤ => 1 / (y+n)^2) (stripSum y) := by
  apply Summable.hasSum
  simpa [one_div] using EisensteinSeries.linear_right_summable y 1 (k := 2) (by decide)

theorem strip_neg (y : ℂ) : stripSum (-y) = stripSum y := by
  unfold stripSum
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => 1 / (y+n)^2)]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show -y + (n:ℂ) = -(y + -n) by ring, neg_sq]

theorem strip_exp {y : ℂ} (hy : y ∈ upper) :
    stripSum y = (2*Real.pi*I)^2 *
      ∑' d : ℕ, (d:ℂ) * exp (2*Real.pi*I*y)^d := by
  have e := EisensteinSeries.qExpansion_identity (k := 1) (by decide) ⟨y,hy⟩
  simpa [stripSum, neg_mul, neg_sq] using e

theorem grouped {z : ℂ} (hz : z ∈ upper) (w : ℂ) :
    HasSum (fun m : ℤ => stripSum (m*z-w) - stripSum (m*z)) (latticeSum z w) := by
  rw [actual_wp hz]
  apply (lattice_hasSum hz w).prod_fiberwise
  intro m
  apply ((strip_hasSum (m*z-w)).sub (strip_hasSum (m*z))).congr_fun
  intro n
  simp only [diffTerm]
  rw [show (m:ℂ)*z-w+n = -(w-(m*z+n)) by ring, neg_sq]

/-- Pair the noncentral horizontal lines. -/
theorem paired_lines {z : ℂ} (hz : z ∈ upper) (w : ℂ) :
    HasSum (fun m : ℕ =>
      stripSum (((m:ℂ)+1)*z-w) + stripSum (((m:ℂ)+1)*z+w) -
      2 * stripSum (((m:ℂ)+1)*z))
      (latticeSum z w - (stripSum w - stripSum 0)) := by
  have h := (grouped hz w).nat_add_neg
  have h' := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, zero_mul, zero_sub,
    neg_zero, strip_neg, Nat.cast_add, Nat.cast_one, Int.cast_natCast, Int.cast_add,
    Int.cast_one, Int.cast_neg, neg_mul] at h'
  convert h' using 1
  · funext m
    rw [show -(((m:ℂ)+1)*z)-w = -(((m:ℂ)+1)*z+w) by ring, strip_neg]
    ring
  · ring

#print axioms strip_exp
#print axioms grouped
#print axioms paired_lines
end MonsterRoute.Torsion
