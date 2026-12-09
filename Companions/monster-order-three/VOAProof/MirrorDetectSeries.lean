import MirrorInterval

/-! A nonzero Laurent coefficient gives a nonzero value somewhere
on the positive interval (1/2,1). Strip the first power and use the
analytic identity theorem on the resulting ordinary power series. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open Set Filter Topology Complex VOA VOA.Huang.HKLLoc VOA.Classification.COne.McRaeO5b
open Channels
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

theorem detect_series {s : ℤ → ℂ} (low : Bound s) (conv : Converges s) (live : ∃ i, s i ≠ 0) :
    ∃ x : ℝ, 1/2 < x ∧ x < 1 ∧ value s x ≠ 0 := by
  obtain ⟨l,hl⟩ := low
  obtain ⟨m,hm,first⟩ := Int.exists_least_of_bdd (P := fun k => s k ≠ 0)
    ⟨l,fun k h => le_of_not_gt (fun e => h (hl k e))⟩ live
  let f (i : ℕ) : ℤ := m+i
  have inj : Function.Injective f := by intro i j h;simpa [f] using h
  let F (z : ℂ) := ∑' i, s (f i) * z^i
  have term {z : ℂ} (n : z ≠ 0) (i : ℕ) :
      s (f i) * z^(f i) = z^m * (s (f i) * z^i) := by
    rw [show f i = m+i from rfl,zpow_add₀ n,zpow_natCast]
    ring
  have sum (z : ℂ) (h : ‖z‖ < 1) : Summable (fun i : ℕ => s (f i)*z^i) := by
    by_cases n : z = 0
    · subst z
      refine summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset ?_)
      intro i p
      by_contra q
      exact p (by simp [show i ≠ 0 from q])
    have a := ((conv z n h).comp_injective inj).mul_left ((z^m)⁻¹)
    exact a.congr fun i => by dsimp only [Function.comp_apply];rw [term n,inv_mul_cancel_left₀ (zpow_ne_zero _ n)]
  have read (z : ℂ) (n : z ≠ 0) : value s z = z^m * F z := by
    have supp : Function.support (fun k => s k * z^k) ⊆ Set.range f := by
      intro k h
      have p := first k (fun e => h (by simp [e]))
      exact ⟨(k-m).toNat,by unfold f;omega⟩
    unfold F;rw [value,← inj.tsum_eq supp,← tsum_mul_left]
    exact tsum_congr (term n)
  have hol : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    exact fun z hz => (differentiableAt_powerSeries _ sum (by simpa using hz : ‖z‖ < 1)).differentiableWithinAt
  have real : AnalyticOnNhd ℝ (fun x : ℝ => F x) (Ioo (-1:ℝ) 1) := by
    intro x hx
    have p : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
      simpa [Real.norm_eq_abs,abs_lt] using hx
    exact (hol _ p).restrictScalars.comp (Complex.ofRealCLM.analyticAt _)
  by_contra! h
  have eq := real.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℂ)) _ from fun _ _ => analyticAt_const)
    isPreconnected_Ioo (show (3/4:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num) (by
      filter_upwards [Ioo_mem_nhds (show (1/2:ℝ) < 3/4 by norm_num)
        (show (3/4:ℝ) < 1 by norm_num)] with x hx
      have n : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith [hx.1])
      have z := h x hx.1 hx.2
      rw [read _ n] at z
      exact (mul_eq_zero.mp z).resolve_left (zpow_ne_zero _ n))
  have t := eq (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
  change F ((0:ℝ):ℂ) = 0 at t
  unfold F at t;rw [tsum_eq_single 0] at t
  · exact hm (by simpa [f] using t)
  intro i n
  simp [n]

theorem detect_exterior {p : ℂ} {s : ℤ → ℂ} {F : ℂ → ℂ}
    (a : Aligned p s F) (r : Regular 1 (fun i => s (-i))) (live : ∃ i, s i ≠ 0) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ complete F x ≠ 0 := by
  obtain ⟨i,t⟩ := live
  obtain ⟨x,lo,hi,h⟩ := detect_series ⟨r.choose,r.choose_spec.1⟩ (r.converges (by simp))
    ⟨-i,by simpa using t⟩
  have pos : 0 < x := by linarith
  have n : (↑(1/x:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (1/x:ℝ) ≠ 0 by positivity)
  refine ⟨1/x,(lt_div_iff₀ pos).mpr (by linarith),(div_lt_iff₀ pos).mpr (by linarith),?_⟩
  intro z
  have q := a.read n
  rw [z,mul_zero,Complex.ofReal_div,Complex.ofReal_one,one_div] at q
  apply h
  unfold value at *
  rw [← (Equiv.neg ℤ).tsum_eq (fun i => s i * (x:ℂ)⁻¹ ^ i)] at q
  simpa [Function.comp_def] using q

#print axioms detect_exterior
end MonsterRoute.Reflection.Single.Series
end
