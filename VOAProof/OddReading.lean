import SignReading
import VOA.Core.SkewSymmetry

/-! The half-integer shift changes the ordinary weight-six relation
by two explicit lower products. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra Module Fractional Canonical.ZhuTest
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} (s : Sample g 2)
local notation "Y" => s.twist.YM
local notation "w" => V.conformalVector

local notation "F" => value s

theorem second_zero (q : V.grading 1 = ⊥) {x} (hx : x ∈ V.grading 2) :
    V.smul x 2 x = 0 := by
  have h : V.smul x 2 x ∈ V.grading 1 := V.smul_mem_grading hx hx 2
  rwa [q,Submodule.mem_bot] at h

theorem skew_zero (q : V.grading 1 = ⊥) {x} (hx : x ∈ V.grading 2) :
    V.smul x 0 x = -(V.smul x 0 x) + V.L (-1) (V.smul x 1 x) := by
  have h := V.skew_mode x x 0
  rw [Twist.first_two] at h
  · norm_num [sgn,← T_eq_Lneg1,PreVertexAlgebra.smul_def] at h ⊢
    exact h
  intro i hi
  rw [show - (0:ℤ)-1-i = -((i:ℤ))-1 by ring]
  change _ • _ • ((V.toPreVertexAlgebra.T ^ i) (V.smul x i x)) = 0
  rcases eq_or_ne i 2 with rfl|n
  · rw [Nat.cast_ofNat,second_zero q hx,map_zero,smul_zero,smul_zero]
  rcases eq_or_ne i 3 with rfl|m
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le
      (show V.smul x 3 x ∈ V.grading 0 from V.smul_mem_grading hx hx 3))
    rw [Nat.cast_ofNat,← hc,map_smul,show (3:ℕ) = 2+1 by decide,pow_succ,End.mul_apply,
      PreVertexAlgebra.T_vacuum,map_zero,smul_zero,smul_zero,smul_zero]
  rw [vanish hx hx _ (by omega),map_zero,smul_zero,smul_zero]

theorem odd_pole (sq : g^2 = 1) (q : V.grading 1 = ⊥) {x} (hx : x ∈ V.grading 2)
    (odd : g x = -x) :
    F (pole V x x) = F (V.smul x 3 x) / 512 - F (V.smul x 1 x) / 128 := by
  have a := odd_series s sq hx hx odd (-1) (by decide) 5 (by decide)
  have b := odd_series s sq hx hx odd (-2) (by decide) 6 (by decide)
  have c := odd_series s sq hx hx odd (-3) (by decide) 7 (by decide)
  have e := congrArg (value s) (skew_zero q hx)
  rw [map_add,map_neg,shift s sq (show V.smul x 1 x ∈ V.grading 2 from V.smul_mem_grading hx hx 1)] at e
  norm_num [Finset.sum_range_succ,cbinom,Finset.prod_range_succ,Nat.factorial,second_zero q hx] at a b c e
  simp only [pole,map_add,map_smul,smul_eq_mul]
  linear_combination c + b/2 - a/8 + e/32

#print axioms odd_pole
end MonsterRoute.Involutions
