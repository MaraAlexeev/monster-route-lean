import SwapExpansion

/-! Opposite choices of the two half turns leave the sign on the
twisted descendant. This identity keeps the common branch choice
out of the later operator comparison. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.LogTensor Finset

theorem cancel_turns (p m : ℤ) (h c : ℂ) (N d : ℕ) (f : ℕ → ℕ → ℂ) :
    omegaPhase (-p-1) ((m:ℂ)+h-d-1) • ∑ l ∈ range (d+1), coeff l •
      (c • ∑ t ∈ range N, ((t.factorial:ℂ)⁻¹) •
        (omegaPhase p (h-m-1+d-l-t) • f l t)) =
    c • ∑ l ∈ range (d+1), ((l.factorial:ℂ)⁻¹) • ∑ t ∈ range N, coeff t • f l t := by
  simp only [smul_eq_mul,Finset.mul_sum,coeff,div_eq_mul_inv]
  refine sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_
  rw [← signs p m h d l t]
  ring

theorem return_index {n : ℕ} (pos : 0 < n) {m k : ℤ} {h : ℂ}
    (base : (k:ℂ)/n = h-m-1) (d l t : ℕ) :
    (((k+((d:ℤ)-l-t)*n:ℤ):ℂ)/n) = h-m-1+d-l-t := by
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  push_cast
  rw [add_div,base,mul_div_cancel_right₀ _ ne]
  ring

#print axioms cancel_turns
end MonsterRoute.PowerSectors.Desc
end
