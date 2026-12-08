import SquareHeads
import ThermalCoefficients

/-! Rescale square weights. The limit can be read after applying
any linear functional, with no topology on the infinite source. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def dilate (x : ℝ) := diagonal V (fun z => scale x ^ (-⌊z.re⌋ : ℤ))

theorem nonzero {x : ℝ} (hx : 0 < x) : scale x ≠ 0 := by
  unfold scale
  exact mul_ne_zero (div_ne_zero Complex.I_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Complex.ofReal_ne_zero.mpr hx.ne')

theorem cool : Tendsto scale (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Continuous scale := by unfold scale; fun_prop
  simpa [show scale 0 = 0 by simp [scale]] using h.continuousWithinAt
    (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto

theorem power_limit {d i : ℤ} (le : i ≤ d) :
    Tendsto (fun x => scale x ^ d * scale x ^ (-i)) (𝓝[>] 0)
      (𝓝 (if i = d then (1:ℂ) else 0)) := by
  have eq : (0:ℂ)^(d-i).toNat = if i = d then 1 else 0 := by
    split
    · rename_i e; simp [e]
    · exact zero_pow (by omega)
  rw [← eq]
  refine (cool.pow (d-i).toNat).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),sub_eq_add_neg,zpow_add₀ (nonzero hx)]

theorem leading (f : A →ₗ[ℂ] ℂ) {d : ℤ} {u : A} (hu : u ∈ gradeLE V d) :
    Tendsto (fun x => scale x ^ d * f (dilate V x u)) (𝓝[>] 0) (𝓝 (f (headAt V d u))) := by
  let S : Submodule ℂ A :=
    { carrier := {v | Tendsto (fun x => scale x ^ d * f (dilate V x v)) (𝓝[>] 0)
          (𝓝 (f (headAt V d v)))}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using Tendsto.add ha hb
      smul_mem' := by
        intro c a ha
        simpa [mul_left_comm] using Tendsto.const_mul c ha }
  refine square_span V S d ?_ hu
  intro i _ le v hv _
  change Tendsto (fun x => scale x ^ d * f (dilate V x v)) _ (𝓝 (f (headAt V d v)))
  rw [head_on V hv]
  simp only [dilate,diag_on V _ hv,Complex.intCast_re,Int.floor_intCast,map_smul,smul_eq_mul]
  by_cases e : i = d <;> simpa [e,mul_assoc] using (power_limit le).mul_const (f v)

theorem weighted_leading (f : A →ₗ[ℂ] ℂ) {a : ℝ} (lo : -1 < a) (hi : a < 1)
    (d : ℤ) (m : ℕ) {u : A} (hu : u ∈ gradeLE V (d-m-2)) :
    Tendsto (fun x => scale x ^ d * (thermal a m x * f (dilate V x u))) (𝓝[>] 0)
      (𝓝 (cusp m * f (headAt V (d-m-2) u))) := by
  refine ((thermal_limit lo hi m).mul (leading V f hu)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : scale x ^ (m+2) * scale x ^ (d-m-2) = scale x ^ d := by
    rw [← zpow_natCast,← zpow_add₀ (nonzero hx),show ((m+2:ℕ):ℤ)+(d-m-2) = d by omega]
  rw [← e]
  ring

#print axioms weighted_leading
end MonsterRoute.Heat
