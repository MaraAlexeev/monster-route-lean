import RadialCover
import VOA.Huang.Convergence
import VOA.Huang.HexagonCloseChart3
import VOA.Huang.HKLLocRational

/-! Continue a regular-equation solution off the ray [1,∞).
For every q in the closed unit disc about 1 except zero, the
half plane with negative scalar product against q maps into the
right half of the unit disc by z ↦ z/(z−q). A single logarithm
therefore suffices in each of LeanVOA's continuation charts. -/
noncomputable section
namespace MonsterRoute.Channels
open Set Complex VOA.Huang VOA.Huang.Convergence VOA.Huang.TensorCat.HexagonClose
open VOA.Huang.FrobeniusLog VOA.Huang.FuchsianODE
set_option maxHeartbeats 1000000

private def dot (z q : ℂ) := z.re*q.re + z.im*q.im

private theorem direction {z : ℂ} (h : ¬(z.im = 0 ∧ 1 ≤ z.re)) (a : 1 ≤ ‖z‖) :
    ∃ q : ℂ, q ≠ 0 ∧ ‖1-q‖ ≤ 1 ∧ dot z q < 0 := by
  by_cases e : z.im = 0
  · have r : (z.re:ℂ) = z := Complex.ext rfl (by simp [e])
    have x : z.re < 1 := lt_of_not_ge (fun g => h ⟨e,g⟩)
    have y : z.re < 0 := by
      by_contra! g
      rw [← r,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg g] at a
      linarith
    exact ⟨1,one_ne_zero,by simp,by simpa [dot] using y⟩
  let t := (z.re+1)/z.im
  let d := 1+t^2
  have p : 0 < d := by unfold d;positivity
  let q : ℂ := ⟨1/d,-t/d⟩
  refine ⟨q,fun k => (ne_of_gt (one_div_pos.mpr p)) (congrArg re k),?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,← normSq_eq_norm_sq]
    simp only [normSq_apply,sub_re,sub_im,one_re,one_im,q]
    field_simp
    unfold d
    nlinarith [sq_nonneg t]
  · change z.re*(1/d)+z.im*(-t/d)<0
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    apply div_neg_of_neg_of_pos _ p
    have : z.im*t = z.re+1 := by unfold t;field_simp
    linarith

private theorem point {z q : ℂ} (p : q ≠ 0) (h : dot z q < 0) :
    z-q ≠ 0 ∧ z/(z-q) ≠ 0 ∧ z/(z-q) ∈ slitPlane ∧ ‖z/(z-q)‖ < 1 ∧ ‖q‖ ≤ ‖z-q‖ := by
  have a : z ≠ 0 := by rintro rfl;norm_num [dot] at h
  have b : z-q ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    unfold dot at h
    nlinarith [sq_nonneg z.re,sq_nonneg z.im])
  unfold dot at h
  refine ⟨b,div_ne_zero a b,mem_slitPlane_iff.mpr (Or.inl ?_),?_,?_⟩
  · rw [div_re,sub_re,sub_im,← add_div]
    exact div_pos (by nlinarith [sq_nonneg z.re,sq_nonneg z.im]) (normSq_pos.mpr b)
  · rw [norm_div,div_lt_one (norm_pos_iff.mpr b),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp only [normSq_apply,sub_re,sub_im]
    nlinarith [sq_nonneg q.re,sq_nonneg q.im]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp only [normSq_apply,sub_re,sub_im]
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]

private theorem chart {G : PowerSeries ℂ} {s b : ℕ} {ν : ℂ}
    {c : ℕ → PowerSeries ℂ} {P : ℕ → Polynomial ℂ}
    (e : ∀ i < s, (1-PowerSeries.X)^b * c i = (P i : PowerSeries ℂ))
    (h : FuchsianEq ν s c G) {q : ℂ} (p : q ≠ 0) (r : ‖1-q‖ ≤ 1) :
    ∃ a : Chart (psEval G), a.S = {z | dot z q < 0} := by
  obtain ⟨g,d,t⟩ := chart_continuation e h p r
  have o : IsOpen {z : ℂ | dot z q < 0} :=
    isOpen_lt (by unfold dot;fun_prop) continuous_const
  let F (z : ℂ) := g (log (z/(z-q)))
  refine ⟨⟨_,?_,o,?_,F,?_,?_⟩,rfl⟩
  · intro x hx y hy a b ha hb hab
    change dot x q < 0 at hx
    change dot y q < 0 at hy
    change dot (a • x + b • y) q < 0
    rw [show dot (a • x + b • y) q = a * dot x q + b * dot y q by
      simp only [dot,add_re,add_im,smul_re,smul_im,smul_eq_mul];ring]
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha] at hab ⊢;simp at hab;simpa [hab] using hy
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
  · intro z hz u hu _
    change dot (u • z) q < 0
    rw [show dot (u • z) q = u * dot z q by simp only [dot,smul_re,smul_im,smul_eq_mul];ring]
    exact mul_neg_of_pos_of_neg hu hz
  · apply DifferentiableOn.analyticOnNhd _ o
    intro z hz
    obtain ⟨nz,n,m,l,_⟩ := point p (show dot z q < 0 from hz)
    have a : log (z/(z-q)) ∈ halfPlane := by
      change (log (z/(z-q))).re < 0
      rw [log_re]
      exact Real.log_neg (norm_pos_iff.mpr n) l
    have v : DifferentiableAt ℂ (fun w : ℂ => w/(w-q)) z :=
      differentiableAt_id.div (differentiableAt_id.sub_const q) nz
    exact (((d _ a).differentiableAt (isOpen_halfPlane.mem_nhds a)).comp z
      (v.clog m)).differentiableWithinAt
  · refine ⟨Real.exp (-chartM q)*‖q‖,mul_pos (Real.exp_pos _) (norm_pos_iff.mpr p),?_⟩
    intro z hz a
    obtain ⟨nz,n,_,_,l⟩ := point p (show dot z q < 0 from hz)
    have u : (log (z/(z-q))).re < -chartM q := by
      rw [log_re,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr n),norm_div,
        div_lt_iff₀ (norm_pos_iff.mpr nz)]
      exact a.trans_le (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le)
    unfold F
    rw [t _ u,exp_log n]
    congr 1
    unfold chartX
    rw [show 1-z/(z-q) = -q/(z-q) by field_simp [nz];ring]
    field_simp [p,nz]

theorem continue_ray {G : PowerSeries ℂ} {ν : ℂ} (h : RatFuchsian 1 ν G) :
    ∃ F : ℂ → ℂ, (∀ z : ℂ, ¬(z.im = 0 ∧ 1 ≤ z.re) → DifferentiableAt ℂ F z) ∧
      ∀ z : ℂ, ‖z‖ < 1 → F z = psEval G z := by
  have a : AnalyticOnNhd ℂ (psEval G) (Metric.ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    intro z hz
    exact (HKLLoc.differentiableAt_powerSeries (fun k => PowerSeries.coeff k G)
      (fun _ t => (summable_of_ratFuchsian (by simp) h t).of_norm)
      (by simpa [Metric.mem_ball] using hz : ‖z‖ < 1)).differentiableWithinAt
  obtain ⟨s,b,c,P,e,u⟩ := h
  simp only [map_one,one_mul] at e
  obtain ⟨F,d,t⟩ := Chart.combine a
  refine ⟨F,?_,t⟩
  intro z n
  apply d z
  rcases lt_or_ge ‖z‖ 1 with l|l
  · exact ⟨Chart.disc _ a,by simpa [Chart.disc,Metric.mem_ball] using l⟩
  obtain ⟨q,p,r,v⟩ := direction n l
  obtain ⟨k,m⟩ := chart e u p r
  exact ⟨k,by rw [m];exact v⟩

#print axioms continue_ray
end MonsterRoute.Channels
