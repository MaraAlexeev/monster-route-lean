import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A primitive on the upper half-plane by transfer from the disk.
This lets us take residues in weight two without using a compactification. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Metric Set Filter
open scoped Topology

def upper : Set ℂ := {z | 0 < z.im}

theorem open_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

theorem upper_connected : IsPreconnected upper :=
  (convex_halfSpace_im_gt 0).isPreconnected

private def diskMap (z : ℂ) := (z-I)/(z+I)
private def halfMap (w : ℂ) := I * ((1+w)/(1-w))

private theorem den {z : ℂ} (h : z ∈ upper) : z+I ≠ 0 := by
  change 0 < z.im at h
  intro eq
  have := congrArg Complex.im eq
  simp at this
  linarith

private theorem disk_mem {z : ℂ} (h : z ∈ upper) :
    diskMap z ∈ ball (0 : ℂ) 1 := by
  have pos := norm_pos_iff.mpr (den h)
  rw [mem_ball, dist_zero_right, diskMap, norm_div, div_lt_one pos]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
  change 0 < z.im at h
  linarith

private theorem den' {w : ℂ} (h : w ∈ ball (0 : ℂ) 1) : 1-w ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e] at h
  simp at h

private theorem half_mem {w : ℂ} (h : w ∈ ball (0 : ℂ) 1) :
    halfMap w ∈ upper := by
  have pos := normSq_pos.mpr (den' h)
  rw [mem_ball, dist_zero_right] at h
  have lt : w.re*w.re+w.im*w.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  change 0 < (I * ((1+w)/(1-w))).im
  simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re,
    add_re, add_im, sub_re, sub_im, one_re, one_im]
  rw [← add_div]
  exact div_pos (by linarith) pos

private theorem back {z : ℂ} (h : z ∈ upper) : halfMap (diskMap z) = z := by
  have nz := den' (disk_mem h)
  rw [halfMap, ← mul_div_assoc, div_eq_iff nz, diskMap]
  have := den h
  field_simp
  ring

theorem upper_primitive {D : ℂ → ℂ} (hd : DifferentiableOn ℂ D upper) :
    IsExactOn D upper := by
  have hm : DifferentiableOn ℂ halfMap (ball 0 1) := by
    intro w hw
    have nz := den' hw
    exact (differentiableAt_const _ |>.mul
      ((differentiableAt_const _ |>.add differentiableAt_id).div
        (differentiableAt_const _ |>.sub differentiableAt_id) nz)).differentiableWithinAt
  have hol : DifferentiableOn ℂ (fun w => D (halfMap w) * deriv halfMap w) (ball 0 1) :=
    (hd.comp hm (fun _ h => half_mem h)).mul (hm.deriv isOpen_ball)
  obtain ⟨G,hG⟩ := hol.isExactOn_ball
  refine ⟨G ∘ diskMap,fun z hz => ?_⟩
  have df : DifferentiableAt ℂ diskMap z :=
    (differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.add (differentiableAt_const _)) (den hz)
  have dg := (hm.differentiableAt (isOpen_ball.mem_nhds (disk_mem hz))).hasDerivAt
  have fg : halfMap ∘ diskMap =ᶠ[𝓝 z] id := by
    filter_upwards [open_upper.mem_nhds hz] with w hw using back hw
  have eq := ((dg.comp z df.hasDerivAt).congr_of_eventuallyEq fg.symm).unique (hasDerivAt_id z)
  have res := (hG _ (disk_mem hz)).comp z df.hasDerivAt
  dsimp only at res
  rwa [back hz, mul_assoc, eq, mul_one] at res

#print axioms upper_primitive
end MonsterRoute.Torsion
