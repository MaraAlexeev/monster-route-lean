import TraceRank
import UniversalRatio
import DiskSeries

/-! A presentation using the source and the symmetry alone. An
arbitrary retraction keeps the statements free of dependent casts.
Every vector used by a row already belongs to the window. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

open Offset
variable {D : ℕ} (P : A →ₗ[ℂ] (gradeLE V D)) (g : Aut V) (N : ℕ)
local notation "E" => gradeLE V D

def equations : Set (Rule E (disk N)) := {e |
  ∃ (p : ℕ) (q : ℤ) (u v : A) (j : ℕ) (r : Fin N),
    0 < p ∧ 0 ≤ q ∧ (p:ℤ)+q+1 ≤ D ∧ u ∈ V.grading p ∧ v ∈ V.grading q ∧
    u ∈ g.twistedEigenspace N j ∧ ((r.val:ℤ)+j)%N = 0 ∧
    e = ⟨P (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2)),
        width D,fun m => P (sqMode V m u v),coefficient r⟩}

theorem obeys_window (inv : retracts V P) (F : A →ₗ[ℂ] Series) (sol : solves V g N F) :
    obeys (equations V P g N) (disk N).val (F.comp (gradeLE V D).subtype) := by
  rintro _ ⟨p,q,u,v,j,r,hp,hq,le,hu,hv,phase,hr,rfl⟩
  have a := gradeLE_mono V le (circle_filtered V hu hv
    ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2))
  have b (m : ℕ) : sqMode V m u v ∈ E :=
    gradeLE_mono V (by omega) (sq_filtered V hu hv m (by omega))
  simp only [LinearMap.comp_apply,returns V P inv a,returns V P inv (b _)]
  exact sol D p q hp hq le u hu v hv j phase r hr

theorem detects_window (inv : retracts V P) (cover : E ≤ circles V D)
    (pos : 0 < N) (per : g^N = 1)
    (l : E →ₗ[ℂ] disk N) (vac : l (P V.vacuum) = 0)
    (sol : obeys (equations V P g N) (AlgHom.id ℂ (disk N)) l) : l = 0 := by
  classical
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr (by
    simpa using small_fg V (D+1))
  let b := Module.finBasis ℂ E
  let L := (disk N).val.toLinearMap.comp (l.comp P)
  have zero : L.comp (gradeLE V D).subtype = 0 := by
    apply reached_all V b P L N inv
    apply le_trans cover
    apply span_product V pos per
    · intro p q hp hq le u hu v hv j phase
      obtain ⟨r,hr⟩ := Offset.choose pos j
      apply limit_product V b P L inv hu hv le r
        ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) (D+2) (by omega)
      have t := sol _ ⟨p,q,u,v,j,r,hp,hq,le,hu,hv,phase,hr,rfl⟩
      have a := congrArg (disk N).val t
      rw [map_add,map_sum,map_zero] at a
      simp only [map_mul] at a
      exact a
    · have h : V.vacuum ∈ E := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
      refine reaches V b P L N inv (fun _ => V.vacuum) (fun _ => h) ?_ ?_
      · intro x _
        apply const_row
        rw [LinearMap.comp_apply,returns V P inv h]
        exact (congrArg (disk N).val vac).trans (map_zero _)
      intro f
      simpa only [zpow_zero,one_mul,head_zero V V.vacuum_mem] using
        leading V f (mem_gradeLE_of_mem_grading V le_rfl V.vacuum_mem)
  apply LinearMap.ext
  intro x
  have t : (l (P x)).val = 0 := LinearMap.congr_fun zero x
  rw [inv x] at t
  exact Subtype.ext t

theorem window_ratio (inv : retracts V P) (cover : E ≤ circles V D)
    (pos : 0 < N) (per : g^N = 1) (u : E) :
    ∃ T ⊆ equations V P g N, T.Finite ∧ ∃ d c : disk N, d ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (f : disk N →ₐ[ℂ] B) (L : E →ₗ[ℂ] B), obeys T f L →
        f d * L u = f c * L (P V.vacuum) := by
  classical
  have : FiniteDimensional ℂ E := Module.Finite.iff_fg.mpr (by simpa using small_fg V (D+1))
  exact universal_ratio (Module.finBasis ℂ E) _ _ _ (detects_window V P g N inv cover pos per)

#print axioms window_ratio
end MonsterRoute.Heat
