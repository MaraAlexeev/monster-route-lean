import BinomialTurn
import ChannelSkew
import ChannelResidue

/-! Sum the coefficient identity for the two skew iterates on a
neighborhood of the collision. -/
noncomputable section
namespace MonsterRoute.Channels
open Complex VOA VOA.Classification.COne.McRaeO5b
set_option maxHeartbeats 1600000

private theorem reindex {d : ℤ → ℂ} {b : ℤ} (l : ∀ n, n < b → d n = 0) (z : ℂ) :
    value d z = ∑' i : ℕ, d (b+i) * z^(b+i:ℤ) := by
  have inj : Function.Injective (fun i : ℕ => b+(i:ℤ)) := by intro i j e;dsimp only at e;omega
  apply (inj.tsum_eq (f:=fun n => d n * z^n) ?_).symm
  intro n h
  by_contra e
  exact h (by dsimp only;rw [l n (by by_contra a;exact e ⟨(n-b).toNat,by dsimp only;omega⟩),zero_mul])

private theorem major {d : ℤ → ℂ} (c : Converges d) (b : ℤ)
    {r : ℝ} (p : 0 < r) (l : r < 1) : Summable (fun i : ℕ => ‖d (b+i)‖ * r^i) := by
  have n : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have inj : Function.Injective (fun i : ℕ => b+(i:ℤ)) := by intro i j e;dsimp only at e;omega
  have a := (c r n (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p];exact l)).norm
  refine ((a.comp_injective inj).mul_right ((r^b)⁻¹)).congr fun i => ?_
  simp only [Function.comp_apply,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  rw [zpow_add₀ p.ne',zpow_natCast]
  field_simp

theorem Reversed.turn {T : ℂ} {d e : ℤ → ℂ} (h : Reversed T d e)
    (c : Converges d) {z : ℂ} (n : z ≠ 0) (w : 1+z ≠ 0) (r : 2*‖z‖ < 1) :
    value e z = (1+z)^(-T-2) * value d (-z/(1+z)) := by
  obtain ⟨b,l,m,h⟩ := h
  have a := binomial_turn (T+b+1) z (fun i => d (b+i)) r
    (major c b (mul_pos zero_lt_two (norm_pos_iff.mpr n)) r)
  rw [reindex m,reindex l,← tsum_mul_left]
  refine Eq.trans ?_ ((congrArg (((-z)^b) * ·) a).trans ?_)
  · rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [h,VOA.Classification.COne.McRaeO5b.negOnePow_eq_zpow,
      mul_right_comm _ _ (z^(b+i:ℤ)),← mul_zpow,neg_one_mul,zpow_add₀ (neg_ne_zero.mpr n),zpow_natCast]
    ring
  · rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show -(T+b+1+i+1) = (-T-2)+((-(b+(i:ℤ)):ℤ):ℂ) by push_cast;ring,
      cpow_add _ _ w,cpow_intCast,zpow_neg,div_zpow,zpow_add₀ (neg_ne_zero.mpr n),zpow_natCast]
    ring

#print axioms Reversed.turn
end MonsterRoute.Channels
