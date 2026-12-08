import WindowEquations
import FiniteReading
import UniqueTwist
import HolomorphicZhu

/-! A finite linear characterization of the lowest energy, using
only ordinary source data in the test. No candidate module, ground
dimension or twisted field is an input to the certificate. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier


open PowerSeries

theorem vacuum_unit : constantCoeff (Z s V.vacuum) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,vacuum_coeff]
  exact s.size_ne

theorem lowest_reading :
    constantCoeff (Z s V.conformalVector) / constantCoeff (Z s V.vacuum) = s.w := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,vacuum_coeff,
    ground s V.conformal_mem,Sample.groundTrace,← s.diag_apply,
    show ((2:ℤ)-1)*N = N by ring]
  have e : (fun i => s.twist.YM V.conformalVector N (s.column i)) = s.w • s.column := by
    funext i
    exact s.twist.L0_weight _ _ (s.basis i).property
  rw [e,map_smul,s.diag_self,smul_eq_mul,mul_div_cancel_right₀ _ s.size_ne]

/-- All quantifiers range over source windows, their linear equations
and scalar truncations. A test can be proposed at any cutoff. -/
def energy_test (g : Aut V) (N : ℕ) (a : ℂ) : Prop :=
  ∃ (D : ℕ) (P : A →ₗ[ℂ] gradeLE V D), 2 ≤ D ∧ retracts V P ∧
    ∃ T ⊆ equations V P g N, T.Finite ∧ ∃ n,
      certifies T n (P V.vacuum) (P V.conformalVector) a

theorem correct (per : g^N = 1) {a : ℂ} (test : energy_test g N a) : a = s.w := by
  obtain ⟨D,P,big,inv,T,inc,_,_,h⟩ := test
  have u : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have v : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  have sol := obeys_window V P g N inv _ (solution s per)
  have sub : obeys T (disk N).val ((Z s).comp (gradeLE V D).subtype) :=
    fun r hr => sol r (inc hr)
  have eq := certifies_sound h sub (by rw [LinearMap.comp_apply,returns V P inv u]; exact vacuum_unit s)
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,returns V P inv v,returns V P inv u,lowest_reading] at eq

theorem complete (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V) :
    energy_test g N s.w := by
  have van := (Canonical.ZhuTest.dimension_iff sr.toStronglyFinite.vacuum_ne_zero).mp
    (holomorphic_dimension V sr hol)
  obtain ⟨D,big,cover⟩ := full_window V sr.c2Cofinite van 2
  obtain ⟨P,hp⟩ := (gradeLE V D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (gradeLE V D).subtype_injective)
  have inv : retracts V P := fun x => LinearMap.congr_fun hp x
  obtain ⟨T,inc,fin,d,c,nz,ratio⟩ := window_ratio V P g N inv cover pos per (P V.conformalVector)
  refine ⟨D,P,big,inv,T,inc,fin,initial d.val,?_⟩
  have u : V.vacuum ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.vacuum_mem
  have v : V.conformalVector ∈ gradeLE V D := mem_gradeLE_of_mem_grading V (by omega) V.conformal_mem
  have sol := obeys_window V P g N inv _ (solution s per)
  have sub : obeys T (disk N).val ((Z s).comp (gradeLE V D).subtype) :=
    fun r hr => sol r (inc hr)
  have eq := certifies_complete sub (v := P V.vacuum) (u := P V.conformalVector)
    (by rw [LinearMap.comp_apply,returns V P inv u]; exact vacuum_unit s) d c nz ratio
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,returns V P inv v,returns V P inv u,lowest_reading] at eq

theorem energy_iff (pos : 0 < N) (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V)
    (a : ℂ) : energy_test g N a ↔ a = s.w :=
  ⟨correct s per,fun eq => eq.symm ▸ complete s pos per sr hol⟩

#print axioms energy_iff
#check energy_iff
end MonsterRoute.Heat
