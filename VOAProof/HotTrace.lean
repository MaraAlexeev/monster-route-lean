import NumericalExistence
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import TwiningTrace
import CharacterBound
import VOA.Moonshine.MoonshineCNTraceBounds

/-! Differentiate on a smaller disk. A scalar series is known to
converge at every positive real radius below one. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology PowerSeries
set_option maxHeartbeats 900000

def analyticValue (d : disk 1) (z : ℂ) := ∑' n : ℕ, coeff n d.val * z^n

theorem value_eq (d : disk 1) {x : ℝ} (hx : 0 < x) :
    analyticValue d (nome 1 x) = evaluate 1 hx d :=
  HasSum.tsum_eq (at_reads hx d)

theorem radius_lt {x y : ℝ} (lt : x < y) : ‖nome 1 y‖ < ‖nome 1 x‖ := by
  simp only [nome,Nat.cast_one,div_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_lt_exp,neg_lt_neg_iff,lt]

theorem analytic_disk (d : disk 1) {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (analyticValue d) (Metric.ball 0 ‖nome 1 x‖) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  refine Complex.differentiableOn_tsum_of_summable_norm (HasSum.summable (at_reads hx d)).norm
    (fun n => (by fun_prop : Differentiable ℂ (fun z => coeff n d.val * z^n)).differentiableOn)
    Metric.isOpen_ball ?_
  intro n z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  simp only [norm_mul,norm_pow]
  gcongr

theorem derivative_reads (d : disk 1) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => ((n:ℂ) * coeff n d.val) * nome 1 x ^ n)
      (nome 1 x * deriv (analyticValue d) (nome 1 x)) := by
  have hz : nome 1 x ∈ Metric.ball (0:ℂ) ‖nome 1 (x/2)‖ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact radius_lt (by linarith)
  have t := Complex.hasSum_deriv_of_summable_norm
    (HasSum.summable (at_reads (half_pos hx) d)).norm
    (fun n => (by fun_prop : Differentiable ℂ (fun z => coeff n d.val * z^n)).differentiableOn)
    Metric.isOpen_ball (by
      intro n z h
      rw [Metric.mem_ball,dist_zero_right] at h
      simp only [norm_mul,norm_pow]
      gcongr) hz
  refine (t.mul_left _).congr_fun ?_
  intro n
  rw [((hasDerivAt_pow n (nome 1 x)).const_mul (coeff n d.val)).deriv]
  cases n with
  | zero => simp
  | succ n => rw [pow_succ]; simp only [Nat.add_one_sub_one]; ring

#print axioms derivative_reads
end MonsterRoute.Heat
end

/-! Only two inserted traces need to converge. Their coefficients
are ordinary graded traces and the same traces weighted by degree. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open VOA.Moonshine.ConwayNorton
variable (sr : StronglyRational V) (g : Aut V) (fin : IsOfFinOrder g)

include fin in
theorem vacuum_converges {x : ℝ} (hx : 0 < x) :
    ∃ a, reads (nome 1 x) (twine sr g V.vacuum) a := by
  let t := x/(2*Real.pi)
  have ht : 0 < t := by unfold t; positivity
  let b := 0-V.centralCharge/24
  have h : Summable (fun n : ℕ => gradedDim (adjointModule V) (b+n) * qParam (imAxis t ht)^n) :=
    Thermal.summable V sr t ht
  have eq : qParam (imAxis t ht) = nome 1 x := by
    rw [qParam_imAxis,show 2*Real.pi*t=x by unfold t; field_simp]
    simp [nome]
  suffices a : Summable (fun n => PowerSeries.coeff n (twine sr g V.vacuum) * nome 1 x ^ n) from
    ⟨_,a.hasSum⟩
  apply Summable.of_norm_bounded h.norm
  intro n
  have dim : (adjointModule V).weight (0+(n:ℂ)) = V.grading (n:ℤ) := by
    rw [zero_add]
    change adjWeight V (n:ℂ) = _
    simpa using adjWeight_cast V (n:ℤ)
  unfold b
  rw [vacuum_trace,gradedDim_shift,dim,eq,norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (gradedAutTrace_norm_le V g fin _) (norm_nonneg _)

def characterDisk : disk 1 :=
  ⟨twine sr g V.vacuum,fun _ hx => vacuum_converges sr g fin hx⟩

theorem energy_converges {x : ℝ} (hx : 0 < x) :
    reads (nome 1 x) (twine sr g V.conformalVector)
      (nome 1 x * deriv (analyticValue (characterDisk sr g fin)) (nome 1 x)) := by
  refine (derivative_reads (characterDisk sr g fin) hx).congr_fun ?_
  intro n
  rw [weighted_trace]
  rw [← vacuum_trace sr]
  rfl

#print axioms energy_converges
end MonsterRoute.Heat.Twining
end

/-! A denominator that survives formally cannot vanish on an
entire temperature interval. This also works arbitrarily close
to the boundary, where its series need not have a limit. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology
set_option maxHeartbeats 900000

theorem hot_value (d : disk 1) (dn : d ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∃ x, ∃ hx : 0 < x, x < b ∧ evaluate 1 hx d ≠ 0 := by
  by_contra! h
  let a := b/2
  have ha : 0 < a := half_pos hb
  have ab : a < b := half_lt_self hb
  let U := Metric.ball (0:ℂ) ‖nome 1 (a/2)‖
  have inside {x : ℝ} (hx : a/2 < x) : nome 1 x ∈ U := by
    rw [show U = Metric.ball (0:ℂ) ‖nome 1 (a/2)‖ from rfl,Metric.mem_ball,dist_zero_right]
    exact radius_lt hx
  have t : Tendsto (nome 1) (𝓝[>] a) (𝓝[≠] (nome 1 a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous (nome 1) by unfold nome; fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun eq => (radius_lt (show a < x from hx)).ne (congrArg norm eq)
  have z : Set.EqOn (analyticValue d) (fun _ => 0) U := by
    apply (analytic_disk d (half_pos ha)).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball (0:ℂ) _).isPreconnected (inside (half_lt_self ha))
    apply t.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ab)] with x hx lt
    have px := ha.trans (show a < x from hx)
    exact (value_eq d px).trans (h x px lt)
  have pos (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have cold : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨n,nz,lt⟩ := ((eventually_nonzero pos cold one_pos d dn).and
    (cold.eventually (eventually_gt_atTop (a/2)))).exists
  exact nz ((value_eq d (pos n)).symm.trans (z (inside lt)))

theorem hot_sequence (d : disk 1) (dn : d ≠ 0) :
    ∃ x : ℕ → ℝ, ∃ hx : ∀ i, 0 < x i, Tendsto x atTop (𝓝 0) ∧
      ∀ i, evaluate 1 (hx i) d ≠ 0 := by
  choose x h lt nz using fun i : ℕ => hot_value d dn (show 0 < 1/((i:ℝ)+1) by positivity)
  exact ⟨x,h,squeeze_zero (fun i => (h i).le) (fun i => (lt i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,nz⟩

#print axioms hot_sequence
end MonsterRoute.Heat
end

/-! On a sequence approaching the hot cusp, the logarithmic
derivative of the actual character is forced by a finite collection
of numerical equations. Other one-point series can stay formal. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

variable (sr : StronglyRational V) (g : Aut V) (fin : IsOfFinOrder g)

theorem character_nonzero : characterDisk sr g fin ≠ 0 := by
  intro h
  have t := congrArg (fun d : disk 1 => PowerSeries.coeff 0 d.val) h
  change PowerSeries.coeff 0 (twine sr g V.vacuum) = PowerSeries.coeff 0 0 at t
  rw [vacuum_trace,Nat.cast_zero,vacuum_one sr,map_zero] at t
  exact one_ne_zero t

def logSlope (d : disk 1) (x : ℝ) :=
  nome 1 x * deriv (analyticValue d) (nome 1 x) / analyticValue d (nome 1 x)

theorem hot_trace (hol : Holomorphic V) (pos : 0 < N) (per : g^N = 1) :
    ∃ (D : ℕ) (P : A →ₗ[ℂ] gradeLE V D), 2 ≤ D ∧ retracts V P ∧
    ∃ T ⊆ rows P g pos, T.Finite ∧
    ∃ x : ℕ → ℝ, ∃ hx : ∀ i, 0 < x i, Tendsto x atTop (𝓝 0) ∧
      ∀ i, analyticValue (characterDisk sr g fin) (nome 1 (x i)) ≠ 0 ∧
      ∀ L : gradeLE V D →ₗ[ℂ] ℂ, obeys T (evaluate 1 (hx i)) L →
        L (P V.vacuum) ≠ 0 →
        L (P V.conformalVector) / L (P V.vacuum) = logSlope (characterDisk sr g fin) (x i) := by
  obtain ⟨D,P,big,inv,T,sub,small,d,c,dn,eq,r⟩ := formal_energy sr g hol pos per
  let w := characterDisk sr g fin
  obtain ⟨x,hx,lim,h⟩ := hot_sequence (d*w) (mul_ne_zero dn (character_nonzero sr g fin))
  refine ⟨D,P,big,inv,T,sub,small,x,hx,lim,?_⟩
  intro i
  have ne := h i
  rw [map_mul] at ne
  obtain ⟨nd,nw⟩ := mul_ne_zero_iff.mp ne
  have v : analyticValue w (nome 1 (x i)) ≠ 0 := (value_eq w (hx i)).symm ▸ nw
  refine ⟨v,?_⟩
  intro L sol nz
  have a := (at_reads (hx i) d).mul (energy_converges sr g fin (hx i))
  rw [eq] at a
  have b := (at_reads (hx i) c).mul (at_reads (hx i) w)
  have ab := HasSum.unique a b
  change evaluate 1 (hx i) d * (nome 1 (x i) * deriv (analyticValue w) (nome 1 (x i))) =
    evaluate 1 (hx i) c * evaluate 1 (hx i) w at ab
  rw [← value_eq w (hx i)] at ab
  have t := r _ _ _ sol
  apply (div_eq_div_iff nz v).mpr
  apply mul_left_cancel₀ nd
  rw [← mul_assoc,t,← mul_assoc,ab]
  ring

#print axioms hot_trace
end MonsterRoute.Heat.Twining
end
