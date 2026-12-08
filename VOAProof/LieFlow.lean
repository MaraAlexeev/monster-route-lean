import StableCartan
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace MonsterRoute.Periodic
open Module LieAlgebra LieSubalgebra NormedSpace Filter Topology
set_option maxHeartbeats 1000000

/-! A bilinear version of the local orbit argument. This avoids
choosing any particular norm on the Lie algebra. -/
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

private theorem undo (D : Op) (x : E) : exp (-D) (exp D x) = x := by
  let +nondep : NormedAlgebra ℚ (Op) := NormedAlgebra.restrictScalars ℚ ℂ (Op)
  change (exp (-D) * exp D) x = x
  rw [← exp_add_of_commute ((Commute.refl D).neg_left),neg_add_cancel,exp_zero]
  rfl

private theorem flow_bij (D : Op) : Function.Bijective (⇑(exp D : Op)) := by
  refine ⟨(show Function.LeftInverse (⇑(exp (-D) : Op)) (⇑(exp D : Op)) from undo D).injective,fun x => ?_⟩
  exact ⟨exp (-D) x,by simpa using undo (-D) x⟩

private theorem flow_preserves (B : E →L[ℂ] E →L[ℂ] E) (D : Op)
    (h : ∀ x y, D (B x y) = B (D x) y + B x (D y)) (x y : E) :
    exp D (B x y) = B (exp D x) (exp D y) := by
  let u (t : ℂ) (v : E) := exp (t • D) v
  let F (t : ℂ) := exp (t • (-D)) (B (u t x) (u t y))
  have du (v : E) (t : ℂ) : HasDerivAt (fun s => u s v) (D (u t v)) t := by
    simpa [u] using (hasDerivAt_exp_smul_const' D t).clm_apply (hasDerivAt_const t v)
  have dF (t : ℂ) : HasDerivAt F 0 t := by
    have e := (hasDerivAt_exp_smul_const (-D) t).clm_apply
      ((B.hasFDerivAt.comp_hasDerivAt t (du x t)).clm_apply (du y t))
    simpa only [mul_apply_eq_comp,neg_apply,map_neg,
      h,Function.comp_apply,neg_add_cancel,ContinuousLinearMap.coe_coe] using e
  have c := is_const_of_deriv_eq_zero (fun t => (dF t).differentiableAt)
    (fun t => (dF t).deriv) 0 1
  apply (flow_bij (-D)).1
  rw [undo]
  simpa [F,u] using c

theorem orbit_neighborhood [FiniteDimensional ℂ E] (B : E →L[ℂ] E →L[ℂ] E)
    (h : ∀ z x y, B z (B x y) = B (B z x) y + B x (B z y))
    (H : Submodule ℂ E) (x : H)
    (span : ∀ v : E, ∃ z : E, ∃ u : H, v = u.val + B z x) :
    ∀ᶠ y in 𝓝 (x : E), ∃ (e : E ≃ₗ[ℂ] E) (u : H), e u = y ∧
      ∀ a b, e (B a b) = B (e a) (e b) := by
  let f := B.comp (ContinuousLinearMap.fst ℂ E H)
  let k := H.subtypeL.comp (ContinuousLinearMap.snd ℂ E H)
  let p : E × H := (0,x)
  have df : HasStrictFDerivAt (fun t => exp (f t)) f p := by
    have z : f p = 0 := by change B 0 = 0; exact map_zero _
    have d : HasStrictFDerivAt exp (1 : Op →L[ℂ] Op) (f p) := z.symm ▸ hasStrictFDerivAt_exp_zero
    exact d.comp p f.hasStrictFDerivAt
  have d := df.clm_apply (k.hasStrictFDerivAt (x := p))
  have fp : f p = 0 := by change B 0 = 0; exact map_zero _
  let : CompleteSpace H := FiniteDimensional.complete ℂ H
  have onto := d.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨z,u,e⟩ := span v
    refine ⟨(z,u),?_⟩
    rw [fp,exp_zero]
    exact e.symm)
  rw [fp,exp_zero] at onto
  change ∀ᶠ y in 𝓝 ((1 : Op) (k p)), _
  rw [← onto,Filter.eventually_map]
  exact Eventually.of_forall fun t =>
    ⟨LinearEquiv.ofBijective (exp (f t)).toLinearMap (flow_bij _),t.2,rfl,
      flow_preserves B (B t.1) (h t.1)⟩

#print axioms orbit_neighborhood
end MonsterRoute.Periodic
