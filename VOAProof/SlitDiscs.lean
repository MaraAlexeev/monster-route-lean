import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! A continuation across the complement of the interval [0,1]
and two local discs suffice to identify the three channels. Each
disc with the interval removed is star convex from its outer real
half, so two real intervals of agreement determine every overlap. -/
noncomputable section
open Set Filter Topology Complex
namespace MonsterRoute.Channels

def slit : Set ℂ := {z | ¬(z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1)}

theorem open_slit : IsOpen slit :=
  (isClosed_eq continuous_im continuous_const |>.inter
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const))).isOpen_compl

private theorem radial {c x : ℝ} (a : |x-c| < 1)
    (p : (c = 0 ∧ x < 0) ∨ (c = 1 ∧ 1 < x)) :
    StarConvex ℝ (x : ℂ) (Metric.ball (c : ℂ) 1 ∩ slit) := by
  have m : (x : ℂ) ∈ Metric.ball (c : ℂ) 1 := by simpa [Metric.mem_ball,dist_eq_norm,
    ← ofReal_sub,Complex.norm_real] using a
  rintro z ⟨hz,h⟩ u v hu hv e
  refine ⟨convex_ball (c : ℂ) 1 m hz hu hv e,?_⟩
  rintro ⟨b,d,f⟩
  simp only [add_im,add_re,smul_im,smul_re,ofReal_im,ofReal_re,smul_eq_mul,mul_zero,
    zero_add] at b d f
  rcases (mul_eq_zero.mp b) with h0|h0
  · subst v
    simp at e
    subst u
    rcases p with p|p <;> linarith
  · have r : z.re < 0 ∨ 1 < z.re := by
      by_contra! k
      exact h ⟨h0,k.1,k.2⟩
    have t : |z.re-c| < 1 :=
      lt_of_le_of_lt (by simpa using abs_re_le_norm (z-(c:ℂ))) (by
        simpa [Metric.mem_ball,dist_eq_norm] using hz : ‖z-(c:ℂ)‖ < 1)
    rw [abs_lt] at t
    rcases p with p|p
    · have n : z.re < 0 := r.resolve_right (by linarith)
      rcases hu.eq_or_lt with hu|hu
      · rw [← hu] at e d; simp at e; rw [e] at d;linarith
      nlinarith [mul_neg_of_pos_of_neg hu p.2,mul_nonpos_of_nonneg_of_nonpos hv n.le]
    · have n : 1 < z.re := r.resolve_left (by linarith)
      rcases hu.eq_or_lt with hu|hu
      · rw [← hu] at e f; simp at e; rw [e] at f;linarith
      nlinarith [mul_lt_mul_of_pos_left p.2 hu,mul_le_mul_of_nonneg_left n.le hv]

private theorem real_accumulation {f g : ℂ → ℂ} {a b x : ℝ} (l : a < x) (r : x < b)
    (h : ∀ t : ℝ, a < t → t < b → f t = g t) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), f z = g z := by
  have t : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono (fun _ ne => ofReal_injective.ne ne)⟩
  apply t.frequently
  have e : ∀ᶠ y in 𝓝[≠] x, y ∈ Ioo a b := eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds l r)
  exact e.frequently.mono (fun y hy => h y hy.1 hy.2)

private theorem agree {S : Set ℂ} {f g : ℂ → ℂ} (o : IsOpen S) (c : IsPreconnected S)
    (u : ∀ z ∈ S, DifferentiableAt ℂ f z) (v : ∀ z ∈ S, DifferentiableAt ℂ g z)
    {x : ℂ} (hx : x ∈ S) (h : ∃ᶠ z in 𝓝[≠] x, f z = g z) : EqOn f g S :=
  (DifferentiableOn.analyticOnNhd (fun z hz => (u z hz).differentiableWithinAt) o).eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (fun z hz => (v z hz).differentiableWithinAt) o) c hx h


private theorem patch {S T : Set ℂ} {f g : ℂ → ℂ} (o : IsOpen S) (p : IsOpen T)
    (u : ∀ z ∈ S, DifferentiableAt ℂ f z) (v : ∀ z ∈ T, DifferentiableAt ℂ g z)
    (a : EqOn f g (S ∩ T)) :
    ∃ h, (∀ z ∈ S ∪ T, DifferentiableAt ℂ h z) ∧ EqOn h f S ∧ EqOn h g T := by
  classical
  let h (z : ℂ) := if z ∈ S then f z else g z
  have x : EqOn h f S := fun _ hz => ite_eq_left hz
  have y : EqOn h g T := fun z hz => by
    by_cases e : z ∈ S
    · exact (x e).trans (a ⟨e,hz⟩)
    · exact ite_eq_right e
  refine ⟨h,?_,x,y⟩
  rintro z (hz|hz)
  · exact (u z hz).congr_of_eventuallyEq (Filter.Eventually.mono (o.mem_nhds hz : ∀ᶠ w in 𝓝 z, w ∈ S)
      (fun _ hw => x hw))
  · exact (v z hz).congr_of_eventuallyEq (Filter.Eventually.mono (p.mem_nhds hz : ∀ᶠ w in 𝓝 z, w ∈ T)
      (fun _ hw => y hw))

def punctured (c : ℂ) := Metric.ball c 1 \ {c}
theorem open_disc (c : ℂ) : IsOpen (punctured c) := Metric.isOpen_ball.sdiff isClosed_singleton

private theorem lens : punctured 0 ∩ punctured 1 = Metric.ball 0 1 ∩ Metric.ball 1 1 := by
  ext z
  refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ⟨⟨h.1,?_⟩,⟨h.2,?_⟩⟩⟩
  · rintro (rfl : z = 0)
    simpa [Metric.mem_ball] using h.2
  · rintro (rfl : z = 1)
    simpa [Metric.mem_ball] using h.1

theorem extend_lens {f g : ℂ → ℂ}
    (u : ∀ z ∈ punctured 0, DifferentiableAt ℂ f z)
    (v : ∀ z ∈ punctured 1, DifferentiableAt ℂ g z)
    (h : ∀ x : ℝ, 4/5 < x → x < 1 → f x = g x) :
    ∀ x : ℝ, 1/2 < x → x < 1 → f x = g x := by
  have e : EqOn f g (punctured 0 ∩ punctured 1) := by
    apply agree ((open_disc 0).inter (open_disc 1)) (by rw [lens];exact
      ((convex_ball (0:ℂ) 1).inter (convex_ball 1 1)).isPreconnected)
      (fun z m => u z m.1) (fun z m => v z m.2) _
      (real_accumulation (x:=9/10) (by norm_num) (by norm_num) h)
    rw [lens]
    norm_num [Metric.mem_ball,dist_eq_norm,← ofReal_one,← ofReal_sub,Complex.norm_real]
  intro x l r
  apply e
  rw [lens]
  refine ⟨?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_ball,dist_eq_norm,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith

private theorem radial_connected {c x : ℝ} (a : |x-c| < 1)
    (p : (c = 0 ∧ x < 0) ∨ (c = 1 ∧ 1 < x)) :
    IsPreconnected (punctured (c : ℂ) ∩ slit) := by
  have nc : (c:ℂ) ∉ slit := by rcases p with p|p <;> simp [slit,p.1]
  rw [show punctured (c:ℂ) ∩ slit = Metric.ball (c:ℂ) 1 ∩ slit by
    unfold punctured; ext z; simp only [mem_inter_iff,Set.mem_sdiff,mem_singleton_iff];aesop]
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  apply (radial a p).isPathConnected
  refine ⟨by simpa [Metric.mem_ball,dist_eq_norm,← ofReal_sub,Complex.norm_real] using a,?_⟩
  simp only [slit,mem_ofPred_eq,ofReal_im,ofReal_re]
  rcases p with p|p <;> grind

private theorem cross : IsPreconnected ((punctured 0 ∪ punctured 1) ∩ slit) := by
  rw [union_inter_distrib_right]
  let z : ℂ := (1:ℂ)/2 + I/4
  have s : z ∈ slit := by norm_num [slit,z]
  have l : z ∈ punctured 0 := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by norm_num),← normSq_eq_norm_sq]
      norm_num [z,normSq_apply]
    · intro e
      have := congrArg Complex.im (show z = 0 from e)
      norm_num [z] at this
  have r : z ∈ punctured 1 := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by norm_num),← normSq_eq_norm_sq]
      norm_num [z,normSq_apply]
    · intro e
      have := congrArg Complex.im (show z = 1 from e)
      norm_num [z] at this
  refine IsPreconnected.union z ⟨l,s⟩ ⟨r,s⟩ ?_ ?_
  · simpa using radial_connected (c:=0) (x:=-1/2) (by norm_num) (by norm_num)
  · simpa using radial_connected (c:=1) (x:=5/4) (by norm_num) (by norm_num)

theorem glue {a b c : ℂ → ℂ} (da : ∀ z ∈ slit, DifferentiableAt ℂ a z)
    (db : ∀ z ∈ punctured 0, DifferentiableAt ℂ b z)
    (dc : ∀ z ∈ punctured 1, DifferentiableAt ℂ c z)
    (ac : ∀ x : ℝ, 1 < x → x < 3/2 → a x = c x)
    (bc : ∀ x : ℝ, 1/2 < x → x < 1 → b x = c x) :
    ∃ f, (∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ f z) ∧
      EqOn f a slit ∧ EqOn f b (punctured 0) ∧ EqOn f c (punctured 1) := by
  have o := (open_disc 0).union (open_disc 1)
  have eq : EqOn b c (punctured 0 ∩ punctured 1) := by
    apply agree ((open_disc 0).inter (open_disc 1)) (by rw [lens];exact
      ((convex_ball (0:ℂ) 1).inter (convex_ball 1 1)).isPreconnected)
      (fun z h => db z h.1) (fun z h => dc z h.2) _
      (real_accumulation (x:=3/4) (by norm_num) (by norm_num) bc)
    rw [lens]
    norm_num [Metric.mem_ball,dist_eq_norm,← ofReal_one,← ofReal_sub,Complex.norm_real]
  obtain ⟨f,df,fb,fc⟩ := patch (open_disc 0) (open_disc 1) db dc eq
  have in_one (x : ℝ) (l : 1 < x) (h : x < 3/2) : (x:ℂ) ∈ punctured 1 := by
    refine ⟨?_,by simp [ne_of_gt l]⟩
    rw [Metric.mem_ball,dist_eq_norm,← ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  have eq' : EqOn f a ((punctured 0 ∪ punctured 1) ∩ slit) := by
    apply agree (o.inter open_slit) cross (fun z h => df z h.1) (fun z h => da z h.2)
      _ (real_accumulation (a:=1) (b:=3/2) (x:=5/4) (by norm_num) (by norm_num)
        (fun x l h => (fc (in_one x l h)).trans (ac x l h).symm))
    exact ⟨Or.inr (in_one _ (by norm_num) (by norm_num)),by norm_num [slit]⟩
  obtain ⟨g,dg,gf,ga⟩ := patch o open_slit df da eq'
  refine ⟨g,?_,ga,fun _ hz => (gf (Or.inl hz)).trans (fb hz),
    fun _ hz => (gf (Or.inr hz)).trans (fc hz)⟩
  intro z hz hz'
  apply dg
  by_cases e : z ∈ slit
  · exact Or.inr e
  simp only [slit,mem_ofPred_eq,not_not] at e
  have zr : (z.re:ℂ) = z := by apply Complex.ext <;> simp [e.1]
  have t : z.re < 1 := lt_of_le_of_ne e.2.2 (fun q => hz' (by rw [← zr,q,ofReal_one]))
  exact Or.inl (Or.inl ⟨by rw [Metric.mem_ball,dist_zero_right,← zr,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg e.2.1];exact t,hz⟩)

#print axioms glue
end MonsterRoute.Channels
