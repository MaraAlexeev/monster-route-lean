import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! A positive element of a split commutative algebra can detect the
whole ideal supported away from its zero set, using a single trace. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open LinearMap
variable {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M]

omit [FiniteDimensional ℂ M] in
private theorem split (f : (I → ℂ) →ₐ[ℂ] Module.End ℂ M) :
    ∃ e : I → I → ℂ, (∀ i, IsIdempotentElem (f (e i))) ∧
      ∀ x, f x = ∑ i, x i • f (e i) := by
  classical
  let e : I → I → ℂ := fun i j => if i = j then 1 else 0
  have proj (i) : IsIdempotentElem (f (e i)) := by
    change f (e i) * f (e i) = f (e i)
    rw [← map_mul]
    congr 1
    ext j
    simp [e]
  have expand (x : I → ℂ) : f x = ∑ i, x i • f (e i) := by
    have t : x = ∑ i, x i • e i := by
      ext j
      simp [Finset.sum_apply,e]
    conv_lhs => rw [t,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f _ _
  exact ⟨e,proj,expand⟩

theorem rational_trace (f : (I → ℂ) →ₐ[ℂ] Module.End ℂ M)
    (x : I → ℂ) (hx : ∀ i, ∃ q : ℚ, x i = (q : ℂ)) :
    ∃ q : ℚ, trace ℂ M (f x) = (q : ℂ) := by
  obtain ⟨e,proj,expand⟩ := split f
  choose q hq using hx
  refine ⟨∑ i, q i * Module.finrank ℂ (range (f (e i))),?_⟩
  rw [expand,map_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,(proj i).isProj_range.trace,hq]

theorem positive_trace (f : (I → ℂ) →ₐ[ℂ] Module.End ℂ M)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ (trace ℂ M (f fun i => (w i : ℂ))).re ∧
    ((trace ℂ M (f fun i => (w i : ℂ))).re = 0 →
      ∀ x : I → ℂ, (∀ i, w i = 0 → x i = 0) → f x = 0) := by
  obtain ⟨e,proj,expand⟩ := split f
  let d := fun i => Module.finrank ℂ (range (f (e i)))
  have tr (i) : trace ℂ M (f (e i)) = (d i : ℂ) := (proj i).isProj_range.trace
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ w i * (d i : ℝ) :=
    mul_nonneg (hw i) (Nat.cast_nonneg _)
  have eq : (trace ℂ M (f fun i => (w i : ℂ))).re = ∑ i, w i * (d i : ℝ) := by
    rw [expand,map_sum,Complex.re_sum]
    simp [tr]
  rw [eq]
  refine ⟨Finset.sum_nonneg nn,fun hz x hx => ?_⟩
  rw [expand]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp hz i hi) with h|h
  · rw [hx i h,zero_smul]
  · have z : trace ℂ M (f (e i)) = 0 := by rw [tr]; exact_mod_cast h
    rw [(proj i).eq_zero_of_trace_eq_zero z,smul_zero]

#print axioms rational_trace
#print axioms positive_trace
end MonsterRoute.Canonical.ZhuTest
