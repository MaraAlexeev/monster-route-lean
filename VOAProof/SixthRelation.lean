import ZhuDimension
import VOA.Modules.ZhuVermaAnArchDLM3Zero

/-! A weight-six calculation motivated by the quadratic Casimirs of
Tuite and Van. The membership of the displayed vector in the span
below is a separate mathematical question. This file proves exactly
what the identity would imply on a lowest space. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra
variable {B : Type} [AddCommGroup B] [Module ℂ B] (V : VertexOperatorAlgebra B)
local notation "w" => V.conformalVector
local notation "T" => V.L (-1)
local notation "U" => V.L (-2)
local notation "R" => V.L (-3)
local notation "P" => V.L (-4)

def pole (a b : B) := V.smul a (-3) b + (2 : ℂ) • V.smul a (-2) b + V.smul a (-1) b

def poleSpace : Submodule ℂ B :=
  Submodule.span ℂ {x | ∃ a ∈ V.grading 2, ∃ b ∈ V.grading 2, x = pole V a b}

private theorem pole_O {a : B} (ha : a ∈ V.grading 2) (b : B) : pole V a b ∈ O V := by
  have e := (O V).sub_mem (Pres_mem_O V (M := 2) ha b 1) (residue_base_mem_O V (M := 2) ha b)
  have c21 : cbz 2 1 = 2 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 2 by omega)
  have c22 : cbz 2 2 = 1 := by simpa using! cbz_natCast_eq_choose (show 2 ≤ 2 by omega)
  have c31 : cbz 3 1 = 3 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 3 by omega)
  have c32 : cbz 3 2 = 3 := by simpa using! cbz_natCast_eq_choose (show 2 ≤ 3 by omega)
  have c33 : cbz 3 3 = 1 := by simpa using! cbz_natCast_eq_choose (show 3 ≤ 3 by omega)
  norm_num [Pres,Finset.sum_range_succ,cbz_zero,c21,c22,c31,c32,c33] at e
  convert e using 1
  unfold pole
  module

theorem poleSpace_le : poleSpace V ≤ O V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,_,rfl⟩
  exact pole_O V ha b

/-- The Virasoro expression predicted for the sum of the poles of
dual primary pairs in Moonshine. Translation powers incorporate
the factorials in the creation formula. -/
def sixthVector : B :=
  (3492/24 : ℂ) • T (T (T (T w))) + (15623/12 : ℂ) • P w +
  (1271/2 : ℂ) • R (T w) + (124 : ℂ) • U (U w) +
  (2*196883 : ℂ) • ((2/(71*6) : ℂ) • T (T (T w)) + (11/852 : ℂ) • R w) +
  (196883 : ℂ) • ((3/(71*2) : ℂ) • T (T w) + (11/852 : ℂ) • U w)

variable (F : B →ₗ[ℂ] ℂ) (h : ℂ) (kill : ∀ x ∈ O V, F x = 0)
  (heval : ∀ x, F (zhuMul V V.conformalVector x) = h * F x)
include kill in
private theorem translate_value {d : ℤ} {x} (hx : x ∈ V.grading d) :
    F (T x) = -(d : ℂ) * F x := by
  have t := kill _ (zhuLgen_mem_O V x)
  rw [V.L_zero_grading _ hx,map_add,map_smul,smul_eq_mul] at t
  linear_combination t

private theorem energy_product_formula (x : B) : zhuMul V w x = U x + (2 : ℂ) • T x + V.L 0 x := by
  rw [zhuMul_homogeneous' _ V.conformal_mem]
  have c21 : cbz 2 1 = 2 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 2 by omega)
  have c22 : cbz 2 2 = 1 := by simpa using! cbz_natCast_eq_choose (show 2 ≤ 2 by omega)
  simp only [show (2 : ℤ).toNat + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,zero_add]
  norm_num [cbz_zero,c21,c22,VertexOperatorAlgebra.L_def,PreVertexAlgebra.smul_def]

include kill heval in
private theorem second_value {d : ℤ} {x} (hx : x ∈ V.grading d) :
    F (U x) = (h + (d : ℂ)) * F x := by
  have eq : F (U x + (2 : ℂ) • T x + V.L 0 x) = h * F x :=
    (congrArg F (energy_product_formula V x).symm).trans (heval x)
  simp only [map_add,map_smul,smul_eq_mul,translate_value V F kill hx,
    V.L_zero_grading _ hx] at eq
  linear_combination eq


include kill heval in
private theorem third_value {d : ℤ} {x} (hx : x ∈ V.grading d) :
    F (R x) = -(2*h + (d : ℂ)) * F x := by
  have e := kill _ (residue_base_mem_O V (M := 2) V.conformal_mem x)
  have c21 : cbz 2 1 = 2 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 2 by omega)
  have c22 : cbz 2 2 = 1 := by simpa using! cbz_natCast_eq_choose (show 2 ≤ 2 by omega)
  norm_num [Finset.sum_range_succ,cbz_zero,c21,c22] at e
  change F (R x) + 2 * F (U x) + F (T x) = 0 at e
  rw [second_value V F h kill heval hx,
    translate_value V F kill hx] at e
  linear_combination e

set_option maxHeartbeats 1000000 in
include kill heval in
theorem sixth_value :
    F (sixthVector V) = (124*h^2 - 434*h + 374) * F w := by
  have a := V.conformal_mem
  have b : T w ∈ V.grading 3 := V.L_neg_one_raise a
  have c : T (T w) ∈ V.grading 4 := V.L_neg_one_raise b
  have d : T (T (T w)) ∈ V.grading 5 := V.L_neg_one_raise c
  have u : U w ∈ V.grading 4 := by
    have u := V.smul_mem_grading a a (-1)
    norm_num at u
    exact u
  have p := kill _ (pole_O V a w)
  change F (P w + (2 : ℂ) • R w + U w) = 0 at p
  rw [map_add,map_add,map_smul,smul_eq_mul,third_value V F h kill heval a,
    second_value V F h kill heval a] at p
  simp only [sixthVector,map_add,map_smul,smul_eq_mul,translate_value V F kill d,
    translate_value V F kill c,third_value V F h kill heval b,third_value V F h kill heval a,
    translate_value V F kill b,translate_value V F kill a,second_value V F h kill heval u,
    second_value V F h kill heval a]
  push_cast at p ⊢
  linear_combination (15623/12) * p

#print axioms poleSpace_le
#print axioms sixth_value
end MonsterRoute.Canonical.ZhuTest
