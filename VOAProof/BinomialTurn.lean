import FractionalLaurent
import VOA.Moonshine.LatticeTwistedScalar
import VOA.Moonshine.HeisenbergTwistedModuleFieldComm
import Mathlib.Data.Nat.Choose.Bounds

/-! A local change of variable for skew iterates. A coarse exponential
bound suffices because agreement is only needed near the collision. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.TwistedReduction Complex
set_option maxHeartbeats 1400000

private theorem coarse (a : ℂ) (B : ℕ) (h : ‖a‖ ≤ B) (i j : ℕ) :
    ‖cbinom (a+i+j) j‖ ≤ (2:ℝ)^(B+i+j) := by
  calc
    _ ≤ ‖cbinom ((B+i+j:ℕ):ℂ) j‖ := by
      rw [cbinom,cbinom,norm_div,norm_div,norm_prod,norm_prod]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro k hk
      have l : 0 ≤ (i:ℝ)+j-k := by
        have : (k:ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.mp hk).le
        linarith
      rw [show a+i+j-k = a+(((i:ℝ)+j-k:ℝ):ℂ) by push_cast;ring,
        show ((B+i+j:ℕ):ℂ)-k = (((B:ℝ)+((i:ℝ)+j-k):ℝ):ℂ) by push_cast;ring]
      refine (norm_add_le ..).trans ?_
      rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg l,
        abs_of_nonneg (by positivity : 0 ≤ (B:ℝ)+((i:ℝ)+j-k))]
      exact add_le_add_left h _
    _ ≤ _ := by
      rw [cbinom_natCast,Complex.norm_natCast]
      exact_mod_cast Nat.choose_le_two_pow (B+i+j) j

private def summand (a z : ℂ) (d : ℕ → ℂ) (p : ℕ × ℕ) :=
  cbinom (a+p.1+p.2) p.2 * d p.1 * (-z)^(p.1+p.2)

private theorem total (a z : ℂ) (d : ℕ → ℂ) (r : 2*‖z‖ < 1)
    (s : Summable (fun i => ‖d i‖ * (2*‖z‖)^i)) : Summable (summand a z d) := by
  obtain ⟨B,h⟩ := exists_nat_ge ‖a‖
  have q := ((s.mul_left ((2:ℝ)^B)).mul_of_nonneg
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 2*‖z‖) r)
    (fun _ => by dsimp;positivity) (fun _ => by dsimp;positivity))
  apply Summable.of_norm_bounded q
  rintro ⟨i,j⟩
  simp only [summand,norm_mul,norm_pow,norm_neg]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coarse a B h i j)
    (norm_nonneg _)) (by positivity)).trans_eq ?_
  ring

private theorem fiber (a z : ℂ) (d : ℕ → ℂ) (r : ‖z‖ < 1) (i : ℕ) :
    HasSum (fun j => summand a z d (i,j)) ((1+z)^(-(a+i+1)) * d i * (-z)^i) := by
  have q : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball,edist_zero_right];exact ENNReal.coe_lt_one_iff.mpr r
  have b := (one_add_cpow_hasFPowerSeriesOnBall_zero (a:=-(a+i+1))).hasSum q
  rw [zero_add] at b
  refine ((b.mul_right (d i)).mul_right ((-z)^i)).congr_fun fun j => ?_
  rw [binomialSeries_apply]
  simp only [summand,List.ofFn_const,List.prod_replicate,smul_eq_mul,← cbinom_eq_ringChoose,
    VOA.Moonshine.LatticeTwisted.cbinom_neg]
  rw [show a+i+1+j-1 = a+i+j by ring,pow_add,neg_pow z j]
  ring

theorem binomial_turn (a z : ℂ) (d : ℕ → ℂ) (r : 2*‖z‖ < 1)
    (s : Summable (fun i => ‖d i‖ * (2*‖z‖)^i)) :
    (∑' k : ℕ, (∑ j ∈ Finset.range (k+1), cbinom (a+k) j * d (k-j)) * (-z)^k) =
      ∑' i : ℕ, (1+z)^(-(a+i+1)) * d i * (-z)^i := by
  have t := (total a z d r s).hasSum
  have b := t.prod_fiberwise (fiber a z d (by linarith [norm_nonneg z]))
  rw [b.tsum_eq]
  apply HasSum.tsum_eq
  have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff
    (f:=summand a z d)).mpr t
  refine h.sigma fun k => ?_
  have q := hasSum_fintype (fun p : Finset.antidiagonal k => summand a z d p.1)
  rw [Finset.sum_coe_sort] at q
  convert q using 1
  · rfl
  rw [← Finset.Nat.sum_antidiagonal_swap]
  change _ = ∑ p ∈ Finset.antidiagonal k, summand a z d (p.2,p.1)
  rw [
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j i => summand a z d (i,j)) k,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [summand]
  simp only [Nat.sub_add_cancel l,Nat.cast_sub l]
  rw [show a+((k:ℂ)-j)+j = a+k by ring]

#print axioms binomial_turn
end MonsterRoute.Channels
