import SlitDiscs

/-! Convex continuation charts approaching the origin along each
radius automatically agree wherever they overlap. -/
noncomputable section
namespace MonsterRoute.Channels
open Set Filter Topology
structure Chart (g : ℂ → ℂ) where
  S : Set ℂ
  convex : Convex ℝ S
  openSet : IsOpen S
  radial : ∀ z ∈ S, ∀ t : ℝ, 0 < t → t ≤ 1 → t • z ∈ S
  F : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ F S
  start : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S, ‖z‖ < r → F z = g z

namespace Chart
variable {g : ℂ → ℂ}

theorem same (a b : Chart g) {z} (u : z ∈ a.S) (v : z ∈ b.S) : a.F z = b.F z := by
  obtain ⟨r,p,e⟩ := a.start
  obtain ⟨s,q,f⟩ := b.start
  let t := min 1 (min r s / (‖z‖+1))
  have h : 0 < t := by unfold t;positivity
  have d : t ≤ 1 := min_le_left ..
  have n : ‖t • z‖ < min r s := by
    have m : t ≤ min r s / (‖z‖+1) := min_le_right ..
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h]
    linarith [(le_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp m]
  have x : t • z ∈ a.S ∩ b.S := ⟨a.radial _ u t h d,b.radial _ v t h d⟩
  apply (a.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (b.analytic.mono inter_subset_right) (a.convex.inter b.convex).isPreconnected x _ ⟨u,v⟩
  filter_upwards [(a.openSet.inter b.openSet).mem_nhds x,
    (isOpen_lt continuous_norm continuous_const).mem_nhds n] with y hy ny
  exact (e y hy.1 (lt_min_iff.mp ny).1).trans (f y hy.2 (lt_min_iff.mp ny).2).symm

def disc (g : ℂ → ℂ) (a : AnalyticOnNhd ℂ g (Metric.ball 0 1)) : Chart g where
  S := Metric.ball 0 1
  convex := convex_ball _ _
  openSet := Metric.isOpen_ball
  radial z h t p q := by
    simp only [Metric.mem_ball,dist_zero_right] at h ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right q (norm_nonneg z)) h
  F := g
  analytic := a
  start := ⟨1,one_pos,fun _ _ _ => rfl⟩

theorem combine (a : AnalyticOnNhd ℂ g (Metric.ball 0 1)) :
    ∃ F, (∀ z : ℂ, (∃ c : Chart g, z ∈ c.S) → DifferentiableAt ℂ F z) ∧
      ∀ z : ℂ, ‖z‖ < 1 → F z = g z := by
  classical
  let F (z : ℂ) := if h : ∃ c : Chart g, z ∈ c.S then h.choose.F z else 0
  have e (b : Chart g) (z : ℂ) (hz : z ∈ b.S) : F z = b.F z := by
    have h : ∃ c : Chart g, z ∈ c.S := ⟨b,hz⟩
    rw [show F z = h.choose.F z from dite_eq_left h]
    exact same _ _ h.choose_spec hz
  refine ⟨F,?_,fun z h => e (disc g a) z (by simpa [disc,Metric.mem_ball] using h)⟩
  rintro z ⟨c,h⟩
  apply (c.analytic z h).differentiableAt.congr_of_eventuallyEq
  filter_upwards [c.openSet.mem_nhds h] with y hy
  exact e c y hy

#print axioms combine
end Chart
end MonsterRoute.Channels
