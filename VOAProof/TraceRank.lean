import LimitProduct
import SpanProduct
import Ward

/-! The vacuum value determines every formal solution of the fractional
circle identities when the source is C₂-cofinite with trivial Zhu algebra. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

variable {D : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℂ (gradeLE V D))
    (P : A →ₗ[ℂ] (gradeLE V D)) (L : A →ₗ[ℂ] Series) {N : ℕ}
local notation "E" => gradeLE V D


open Offset

def solves (g : Aut V) (N : ℕ) (F : A →ₗ[ℂ] Series) : Prop :=
  ∀ (D p : ℕ) (q : ℤ), 0 < p → 0 ≤ q → (p:ℤ)+q+1 ≤ D →
    ∀ u ∈ V.grading p, ∀ v ∈ V.grading q, ∀ j, u ∈ g.twistedEigenspace N j →
    ∀ r : Fin N, ((r.val:ℤ)+j)%N = 0 →
      F (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2)) +
        ∑ m ∈ range (width D), thermalSeries (left r) (right r) m * F (sqMode V m u v) = 0

variable {g : Aut V} (pos : 0 < N) (per : g^N = 1)
include pos per
include b in
theorem zero_on_window [DecidableEq ι] (inv : retracts V P)
    (cover : E ≤ circles V D) (vac : L V.vacuum = 0) (sol : solves V g N L) :
    L.comp (gradeLE V D).subtype = 0 := by
  apply reached_all V b P L N inv
  apply le_trans cover
  apply span_product V pos per
  · intro p q hp hq le u hu v hv j phase
    obtain ⟨r,hr⟩ := Offset.choose pos j
    exact limit_product V b P L inv hu hv le r _ _ (by omega) _ (sol D p q hp hq le u hu v hv j phase r hr)
  · have h : V.vacuum ∈ E := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
    refine reaches V b P L N inv (fun _ => V.vacuum) (fun _ => h) ?_ ?_
    · intro x _
      apply const_row
      rw [LinearMap.comp_apply,returns V P inv h,vac]
    intro f
    simpa only [zpow_zero,one_mul,head_zero V V.vacuum_mem] using
      leading V f (mem_gradeLE_of_mem_grading V le_rfl V.vacuum_mem)

theorem trace_rank (cof : C2Cofinite V) (van : ∀ p : ℤ, 0 < p → V.grading p ≤ O V)
    (vac : L V.vacuum = 0) (sol : solves V g N L) : L = 0 := by
  classical
  apply LinearMap.ext
  intro x
  obtain ⟨d,h⟩ := exists_mem_gradeLE V x
  obtain ⟨w,le,cover⟩ := full_window V cof van d.toNat
  let S := gradeLE V (w:ℤ)
  have : FiniteDimensional ℂ S := Module.Finite.iff_fg.mpr (by
    simpa [S] using small_fg V (w+1))
  obtain ⟨P,inv⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have zero := zero_on_window V (D := w) (Module.finBasis ℂ S) P L pos per
    (fun x => LinearMap.congr_fun inv x) cover vac sol
  exact LinearMap.congr_fun zero ⟨x,gradeLE_mono V (by omega) h⟩

#print axioms trace_rank
end MonsterRoute.Heat
