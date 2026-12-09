import SplitFourier

/-! Recover the split S law from the law on the Fourier labels. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

theorem extract (C : ZMod p → ZMod p → ℂ) (a j : ZMod p) :
    ∑ b, ZMod.stdAddChar (b*(-j)) * traceRow C a b = (p:ℂ)*C a j := by
  simp only [traceRow, mul_sum, ← mul_assoc, ← map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  simp only [← sum_mul, sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card, neg_add_eq_zero, ite_mul]

theorem recover {C D : ZMod p → ZMod p → ℂ}
    (h : ∀ a b, traceRow D a b = traceRow C b (-a)) : D = splitS C := by
  funext a j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℂ) ≠ 0)
  rw [← extract, ← extract]
  simp only [h, row_S]

theorem sum_row (C : ZMod p → ZMod p → ℂ) (a : ZMod p) :
    ∑ b, traceRow C a b = (p:ℂ)*C a 0 := by simpa using extract C a 0

#print axioms recover
#print axioms sum_row
end MonsterRoute.Torsion
