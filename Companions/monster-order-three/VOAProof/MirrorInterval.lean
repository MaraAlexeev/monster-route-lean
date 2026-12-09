import MirrorActualValues

/-! A comparison of the reversed product near 1 extends to the whole
real overlap. On the negative axis the principal power is always
taken as a positive radial power times the *same* constant phase. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open Set Filter Topology Complex VOA VOA.Huang.HKLLoc VOA.Classification.COne.McRaeO5b
open Channels
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The punctured-disc argument from ChannelResidue.analytic, where
it is private. Split off the finite principal part. -/
private theorem holomorphic {s : ℤ → ℂ} {k : ℤ} (l : ∀ m, m < k → s m = 0)
    (c : Converges s) {z : ℂ} (nz : z ≠ 0) (h : ‖z‖ < 1) :
    DifferentiableAt ℂ (value s) z := by
  let L := (-k).toNat
  let g (w : ℂ) := ∑ j ∈ Finset.range L, s (-((j:ℤ)+1)) * w^(-((j:ℤ)+1))
  have a (w : ℂ) (n : w ≠ 0) (t : ‖w‖ < 1) :
      HasSum (fun j : ℕ => s j * w^j) (value s w - g w) :=
    hasSum_nat_of_int L (fun i hi => l _ (by unfold L at hi;omega)) (c w n t).hasSum
  have b (w : ℂ) (t : ‖w‖ < 1) : Summable (fun j : ℕ => s j * w^j) := by
    by_cases n : w = 0
    · subst w
      refine summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset ?_)
      intro i p
      by_contra f
      exact p (by simp [show i ≠ 0 from f])
    exact (a w n t).summable
  have d : DifferentiableAt ℂ g z := by
    unfold g
    fun_prop (disch:=simp [nz])
  apply ((differentiableAt_powerSeries (fun j => s j) b h).add d).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds nz,isOpen_lt continuous_norm continuous_const |>.mem_nhds h]
    with w n t
  simp only [Pi.add_apply,(a w n t).tsum_eq,sub_add_cancel]

theorem ray_power {x : ℝ} (h : 0 < x) {b : ℂ} (n : b ≠ 0) (p : ℂ) :
    (b * (x:ℂ)) ^ p = (x:ℂ)^p * b^p := by
  have z : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero n z),cpow_def_of_ne_zero z,cpow_def_of_ne_zero n,
    log_mul_ofReal _ h _ n,Complex.ofReal_log h.le,add_mul,Complex.exp_add]

private theorem on_ray {p : ℂ} {s : ℤ → ℂ} {F : ℂ → ℂ} (a : Aligned p s F)
    (l : Bound s) (d : Converges s) {c : ℂ} (nc : ‖c‖ = 1)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (fun t : ℝ => complete F (c * (t:ℂ))) x := by
  have n : c ≠ 0 := by intro e;rw [e,norm_zero] at nc;norm_num at nc
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have m : ‖c*(x:ℂ)‖ < 1 := by simpa [norm_mul,nc,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2
  obtain ⟨k,h⟩ := l
  let E := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}
  have o : IsOpen E := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hol : AnalyticAt ℂ (value s) (c*(x:ℂ)) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (holomorphic h d hz.1 hz.2).differentiableWithinAt)
      o _ ⟨mul_ne_zero n nz,m⟩
  have pow : AnalyticAt ℂ (fun z : ℂ => z^p) (x:ℂ) :=
    analyticAt_id.cpow analyticAt_const (Or.inl hx.1)
  have re : AnalyticAt ℝ (fun t : ℝ => (t:ℂ)) x := Complex.ofRealCLM.analyticAt _
  have a₁ := AnalyticAt.comp (f := fun t : ℝ => c*(t:ℂ)) (hol.restrictScalars (𝕜 := ℝ)) (analyticAt_const.mul re)
  have a₂ := (AnalyticAt.comp (f := fun t : ℝ => (t:ℂ)) (pow.restrictScalars (𝕜 := ℝ)) re).mul (analyticAt_const (v := c^p))
  apply (a₁.div a₂ (mul_ne_zero (show (x:ℂ)^p ≠ 0 from cpow_ne_zero_iff.mpr (.inl nz)) (show c^p ≠ 0 from cpow_ne_zero_iff.mpr (.inl n)))).congr
  filter_upwards [Ioi_mem_nhds hx.1] with t ht
  have z : (t:ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  symm;change complete F (c*(t:ℂ)) = value s (c*(t:ℂ)) / ((t:ℂ)^p*c^p)
  rw [a.read (mul_ne_zero n z),← ray_power ht n]
  exact (mul_div_cancel_left₀ _ (cpow_ne_zero_iff.mpr (.inl (mul_ne_zero n z)))).symm

theorem extend_inner {p q : ℂ} {s t : ℤ → ℂ} {F G : ℂ → ℂ}
    (a : Aligned p s F) (b : Aligned q t G)
    (l : Regular 1 s) (r : Regular (-1) t) (c : ℂ)
    (near : ∀ x : ℝ, 2/3 < x → x < 1 → c * complete F x = complete G ((x:ℂ)-1)) :
    ∀ x : ℝ, 1/2 < x → x < 1 → c * complete F x = complete G ((x:ℂ)-1) := by
  have left : AnalyticOnNhd ℝ (fun x : ℝ => c * complete F x) (Ioo (1/2:ℝ) 1) := by
    intro x hx
    have h := on_ray a (show Bound s from ⟨l.choose,l.choose_spec.1⟩) (l.converges (by simp))
      (c := 1) (by simp) (x := x) ⟨by linarith [hx.1],hx.2⟩
    exact analyticAt_const.mul (by simpa only [one_mul] using h)
  have right : AnalyticOnNhd ℝ (fun x : ℝ => complete G ((x:ℂ)-1)) (Ioo (1/2:ℝ) 1) := by
    intro x hx
    have h := on_ray b (show Bound t from ⟨r.choose,r.choose_spec.1⟩) (r.converges (by simp))
      (c := -1) (by simp) (x := 1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    simpa [Function.comp_def] using h.comp (analyticAt_const.sub analyticAt_id)
  have eq := left.eqOn_of_preconnected_of_eventuallyEq right isPreconnected_Ioo
    (show (3/4:ℝ) ∈ Ioo (1/2:ℝ) 1 by constructor <;> norm_num) (by
      filter_upwards [Ioo_mem_nhds (show (2/3:ℝ) < 3/4 by norm_num)
        (show (3/4:ℝ) < 1 by norm_num)] with x hx
      exact near x hx.1 hx.2)
  exact fun _ a b => eq ⟨a,b⟩

#print axioms extend_inner
end MonsterRoute.Reflection.Single.Series
end
