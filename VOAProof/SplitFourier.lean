import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp

/-! Fourier transform of the split character array. Signs here are those
of EMS. The central charge is 24, so translation has no extra scalar. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

def traceRow (C : ZMod p → ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ j, ZMod.stdAddChar (b*j) * C a j

def splitS (C : ZMod p → ZMod p → ℂ) (a j : ZMod p) : ℂ :=
  (∑ k, ∑ l, ZMod.stdAddChar (-(a*l+j*k)) * C k l) / (p : ℂ)

def splitT (C : ZMod p → ZMod p → ℂ) (a j : ZMod p) : ℂ :=
  ZMod.stdAddChar (a*j) * C a j

theorem row_T (C : ZMod p → ZMod p → ℂ) (a b : ZMod p) :
    traceRow (splitT C) a b = traceRow C a (b+a) := by
  simp only [traceRow, splitT, add_mul, map_add_eq_mul, mul_assoc]

private theorem kernel (a b k l : ZMod p) :
    (∑ j, ZMod.stdAddChar (b*j) * ZMod.stdAddChar (-(a*l+j*k))) =
      if k = b then (p : ℂ) * ZMod.stdAddChar (-a*l) else 0 := by
  have eq (j : ZMod p) : b*j + -(a*l+j*k) = j*(b-k) + -a*l := by ring
  simp_rw [← map_add_eq_mul, eq]
  simp only [map_add_eq_mul, ← sum_mul, sum_mulShift (b-k) (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, sub_eq_zero]
  by_cases h : k = b
  · simp [h]
  · simp [h,Ne.symm h]

theorem row_S (C : ZMod p → ZMod p → ℂ) (a b : ZMod p) :
    traceRow (splitS C) a b = traceRow C b (-a) := by
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold traceRow splitS
  simp only [← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc]
  rw [sum_comm]
  have eq (k : ZMod p) :
      (∑ j, ∑ l, ZMod.stdAddChar (b*j) * ZMod.stdAddChar (-(a*l+j*k)) * C k l) =
      if k = b then (p : ℂ) * traceRow C b (-a) else 0 := by
    rw [sum_comm]
    simp only [← sum_mul, kernel]
    by_cases h : k = b
    · subst k
      simp only [ite_true, traceRow, mul_sum, mul_assoc]
    · simp [h]
  simp only [eq, sum_ite_eq', mem_univ, ite_true]
  exact mul_div_cancel_left₀ _ nz

#print axioms row_S
#print axioms row_T
end MonsterRoute.Torsion
