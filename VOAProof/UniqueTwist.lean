import TraceRank
import TraceSeparation
import ZhuDimension

/-! Uniqueness, conditional only on existence of the two modules
being compared. No analytic continuation of twisted traces is used. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "T" => s.twist

open Offset PowerSeries
variable (t : Sample g N)

theorem solution (per : g^N = 1) : solves V g N (Z s) := by
  intro D p q hp _ le u hu v hv j phase r hr
  simp only [sqMode_of_mem_grading V hu,Int.toNat_natCast]
  apply ward s per hp hu hv phase r hr
  · exact cut_at V hu hv (by unfold width; omega)
  · intro i big
    exact cut_at V hu hv (K := D) (by omega) _ (by omega)

def cross : A →ₗ[ℂ] Series :=
  Z t V.vacuum • Z s - Z s V.vacuum • Z t

theorem cross_solves (per : g^N = 1) : solves V g N (cross s t) := by
  intro D p q hp hq le u hu v hv j phase r hr
  have a := solution s per D p q hp hq le u hu v hv j phase r hr
  have b := solution t per D p q hp hq le u hu v hv j phase r hr
  have rearrange (h x y : Series) :
      h * (Z t V.vacuum * x - Z s V.vacuum * y) =
        Z t V.vacuum * (h*x) - Z s V.vacuum * (h*y) := by ring
  simp only [cross,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,rearrange,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  linear_combination Z t V.vacuum * a - Z s V.vacuum * b

theorem proportional (per : g^N = 1) (pos : 0 < N) (cof : C2Cofinite V)
    (van : ∀ p : ℤ, 0 < p → V.grading p ≤ O V) (u : A) :
    Z t V.vacuum * Z s u = Z s V.vacuum * Z t u := by
  have zero := trace_rank V (cross s t) pos per cof van
    (by simp [cross,mul_comm]) (cross_solves s t per)
  exact sub_eq_zero.mp (LinearMap.congr_fun zero u)

theorem vacuum_coeff : PowerSeries.coeff 0 (Z s V.vacuum) = s.size := by
  have h := ground s V.vacuum_mem
  apply (div_eq_one_iff_eq s.size_ne).mp
  rw [h,Sample.groundTrace,s.twist.vacuum_YM,← s.diag_apply]
  norm_num
  exact (div_eq_one_iff_eq s.size_ne).mpr s.diag_self

theorem unique_twist (pos : 0 < N) (per : g^N = 1) (cof : C2Cofinite V)
    (nz : V.vacuum ≠ 0) (dim : finrank ℂ (VOA.A V) = 1) : Same s t := by
  have van := (Canonical.ZhuTest.dimension_iff nz).mp dim
  apply same_of_ground_trace s t pos per
  intro d u hu
  have h := congrArg (PowerSeries.coeff 0) (proportional s t per pos cof van u)
  have mult (a b : Series) : PowerSeries.coeff 0 (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul]
  rw [mult,mult,vacuum_coeff,vacuum_coeff] at h
  rw [← ground s hu,← ground t hu,div_eq_div_iff s.size_ne t.size_ne]
  simpa only [mul_comm] using h

#print axioms proportional
#print axioms unique_twist
#check unique_twist
end MonsterRoute.Heat
