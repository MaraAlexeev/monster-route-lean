import HorizontalMeans
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Holomorphic remainders on the open unit disk give exactly the
locally uniform tails used by the residue proof. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Metric Filter

def nome (p : ℕ) (z : ℂ) := exp (2*Real.pi*I*(z/p))

theorem nome_mem {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upper) :
    nome p z ∈ ball (0 : ℂ) 1 := by
  change 0 < z.im at hz
  rw [mem_ball, dist_zero_right, nome, norm_exp, Real.exp_lt_one_iff]
  rw [show 2*(Real.pi:ℂ)*I*(z/p) = (2*(Real.pi:ℂ)*I*z)/p by ring]
  simp [div_re, mul_re, mul_im, normSq_apply]
  rw [neg_div, neg_lt_zero]
  positivity

theorem wave_eval {p : ℕ} (hp : 0 < p) (k : ℕ) (x : ℝ) :
    wave p k x = nome p (line p x)^k := by
  change exp (freq _ * _) = _
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [nome, ← exp_nat_mul, line, freq, Int.cast_natCast]
  congr 1
  field_simp

theorem wave_norm (p : ℕ) (k : ℤ) (x : ℝ) : ‖wave p k x‖ = ‖wave p k 0‖ := by
  simp only [wave, ContinuousMap.coe_mk, norm_exp, mul_add, add_re]
  simp [freq]

theorem wave_tail {p : ℕ} (hp : 0 < p) {N : ℕ} {R : C(ℝ, ℂ)}
    {f : ℂ → ℂ} (hol : DifferentiableOn ℂ f (ball 0 1))
    (ev : ∀ x, R x = f (nome p (line p x)) * nome p (line p x)^N) : Tail p N R := by
  let c (k : ℕ) := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  let v (k : ℕ) := c k • wave p ((k+N : ℕ) : ℤ)
  have series (x : ℝ) : HasSum (fun k => v k x) (R x) := by
    rw [ev]
    have t := (hasSum_taylorSeries_on_ball hol (nome_mem hp (line_mem p x))).mul_right
      (nome p (line p x)^N)
    apply t.congr_fun
    intro k
    simp only [v,c,ContinuousMap.smul_apply,wave_eval hp,smul_eq_mul,sub_zero,pow_add]
    ring
  have absSum := (series 0).summable.norm
  have eq : (fun x => ∑' k, v k x) = R := funext fun x => (series x).tsum_eq
  have hu := tendstoUniformly_tsum (f := fun k x => v k x) absSum (by
    intro k x
    simp only [v, ContinuousMap.smul_apply, norm_smul]
    rw [wave_norm p _ x])
  rw [eq] at hu
  refine ⟨c, ?_⟩
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, v k) atTop (nhds R)
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  simpa only [ContinuousMap.sum_apply] using hu.tendstoLocallyUniformly

#print axioms nome_mem
#print axioms wave_eval
#print axioms wave_tail
end MonsterRoute.Torsion
