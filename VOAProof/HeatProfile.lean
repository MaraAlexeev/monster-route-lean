import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A small class of bounded functions for scaling Lambert series.
The values at zero and infinity are understood as one-sided limits. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

structure Profile (f : ℝ → ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn f (Set.Ioi 0)
  start : Tendsto f (𝓝[>] 0) (𝓝 a)
  finish : Tendsto f atTop (𝓝 0)

namespace Profile
variable {f : ℝ → ℝ} {a : ℝ}

theorem scale (p : Profile f a) (c : ℝ) : Profile (fun x => c * f x) (c*a) :=
  ⟨continuousOn_const.mul p.cont,p.start.const_mul c,by simpa using p.finish.const_mul c⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (p : ∀ i ∈ s, Profile (F i) (A i)) :
    Profile (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) :=
  ⟨continuousOn_finsetSum _ (fun i hi => (p i hi).cont),
   tendsto_finsetSum _ (fun i hi => (p i hi).start),
   by simpa using tendsto_finsetSum s (fun i hi => (p i hi).finish)⟩

theorem bound (p : Profile f a) : ∃ M : ℝ, ∀ x, 0 < x → |f x| ≤ M := by
  obtain ⟨l,hl,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (p.start.abs.eventually (gt_mem_nhds (show |a| < |a|+1 by linarith)))
  obtain ⟨r,large⟩ := eventually_atTop.1
    (p.finish.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))
  obtain ⟨b,hb⟩ := isCompact_Icc.bddAbove_image
    (p.cont.abs.mono (show Set.Icc l r ⊆ Set.Ioi 0 from fun _ h => hl.trans_le h.1))
  refine ⟨max (|a|+1) (max b 1),fun x hx => ?_⟩
  rcases lt_or_ge x l with h|h
  · exact (le_of_lt (small ⟨hx,h⟩)).trans (le_max_left _ _)
  rcases le_or_gt r x with t|t
  · exact (large x t).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (hb ⟨x,⟨h,t.le⟩,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))

end Profile

theorem gap_pos {x : ℝ} (hx : 0 < x) : 0 < 1-Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem ratio : Tendsto (fun x : ℝ => x / (1-Real.exp (-x))) (𝓝[>] 0) (𝓝 1) := by
  have d : HasDerivAt (fun x : ℝ => 1-Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg.exp.const_sub 1)
  have t := d.tendsto_slope_zero.mono_left (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))
  simpa [div_eq_mul_inv,mul_comm] using t.inv₀ (by norm_num)

theorem exp_tail {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => x^n * Real.exp (-(b*x))) atTop (𝓝 0) := by
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hb)
  have z := t.div_const (b^n)
  rw [zero_div] at z
  refine z.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,id_eq,mul_pow]
  field_simp

def atom (b : ℝ) (k j : ℕ) (x : ℝ) :=
  x^(k+1) * Real.exp (-(b*x)) * Real.exp (-x)^j / (1-Real.exp (-x))^(j+1)

theorem atom_profile {b : ℝ} (hb : 0 < b) {k j : ℕ} (le : j ≤ k) :
    Profile (atom b k j) (if j = k then 1 else 0) := by
  constructor
  · intro x hx
    have h := gap_pos hx
    unfold atom
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have a := (((t.pow (k-j)).mul (ratio.pow (j+1))).mul (Real.continuous_exp.continuousAt.tendsto.comp (t.const_mul b).neg)).mul ((Real.continuous_exp.continuousAt.tendsto.comp t.neg).pow j)
    have goal : (0:ℝ)^(k-j) * 1^(j+1) * Real.exp (-(b*0)) * Real.exp (-0)^j =
        if j = k then 1 else 0 := by
      split
      · subst j; simp
      · simp [zero_pow (by omega : k-j ≠ 0)]
    simp only [Function.comp_def] at a
    rw [goal] at a
    refine a.congr' (Eventually.of_forall fun x => ?_)
    unfold atom
    rw [div_pow,← mul_div_assoc,← pow_add,show k-j+(j+1)=k+1 by omega]
    ring
  · have t := Real.tendsto_exp_neg_atTop_nhds_zero
    have e := ((exp_tail hb (k+1)).mul (t.pow j)).div
      ((tendsto_const_nhds (x := (1:ℝ)) |>.sub t).pow (j+1)) (by simp)
    simp only [zero_mul,zero_div] at e
    exact e

#print axioms atom_profile
end MonsterRoute.Heat
