import Mathlib.Analysis.Analytic.Binomial
import VOA.Moonshine.HeisenbergTwistedModuleReduction

/-! Remove a fractional monodromy at the origin. At the iterate
point z=1 this multiplies a Laurent series by (1+r)^p, r=z−1.
The new coefficients are the finite fractional binomial sums. -/
noncomputable section
open VOA VOA.TwistedReduction Complex
namespace MonsterRoute.Channels

def shift (p : ℂ) (d : ℤ → ℂ) (m : ℤ) : ℂ := ∑ᶠ i : ℕ, cbinom p i * d (m-i)

theorem shift_zero {d : ℤ → ℂ} {k : ℤ} (l : ∀ m, m < k → d m = 0) (p : ℂ) (m : ℤ)
    (h : m < k) : shift p d m = 0 := by
  unfold shift
  exact finsum_eq_zero_of_forall_eq_zero (fun i => by rw [l _ (by omega),mul_zero])

theorem shift_finite {d : ℤ → ℂ} {k : ℤ} (l : ∀ m, m < k → d m = 0) (p : ℂ) (m : ℤ) :
    Function.HasFiniteSupport (fun i : ℕ => cbinom p i * d (m-i)) := by
  refine (Set.finite_Iic (m-k).toNat).subset ?_
  intro i h
  by_contra e
  change ¬i ≤ (m-k).toNat at e
  exact h (by dsimp only;rw [l _ (by omega),mul_zero])

private theorem binomial (p : ℂ) {r : ℂ} (h : ‖r‖ < 1) :
    HasSum (fun i : ℕ => cbinom p i * r ^ i) ((1+r)^p) := by
  have q : r ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball,edist_zero_right]
    exact ENNReal.coe_lt_one_iff.mpr h
  have b := (one_add_cpow_hasFPowerSeriesOnBall_zero (a:=p)).hasSum q
  rw [zero_add] at b
  refine b.congr_fun fun i => ?_
  rw [binomialSeries_apply,cbinom_eq_ringChoose]
  simp [List.ofFn_const,List.prod_replicate]

private def diagonal : (ℤ × ℕ) ≃ (ℕ × ℤ) where
  toFun x := (x.2,x.1-x.2)
  invFun y := (y.2+y.1,y.1)
  left_inv x := by simp
  right_inv y := by simp

theorem shift_sum {d : ℤ → ℂ} {k : ℤ} (l : ∀ m, m < k → d m = 0) (p : ℂ)
    {r a : ℂ} (nz : r ≠ 0) (h : ‖r‖ < 1) (e : HasSum (fun m => d m * r^m) a) :
    HasSum (fun m => shift p d m * r^m) ((1+r)^p * a) := by
  have b := binomial p h
  have t := b.mul e (b.summable.norm.mul_norm e.summable.norm).of_norm
  apply (diagonal.hasSum_iff.mpr t).prod_fiberwise
  intro m
  have f := shift_finite l p m
  unfold shift
  rw [← tsum_eq_finsum (L:=SummationFilter.unconditional ℕ) f]
  refine ((summable_of_hasFiniteSupport f).hasSum.mul_right (r^m)).congr_fun (fun i => ?_)
  symm
  change (cbinom p i * d (m-i)) * r^m = (cbinom p i * r^i) * (d (m-i) * r^(m-i:ℤ))
  rw [zpow_sub₀ nz,zpow_natCast]
  field_simp

#print axioms shift_sum
end MonsterRoute.Channels
