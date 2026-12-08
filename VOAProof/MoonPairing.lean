import InversionUnique

/-! The normalized weight-two form identifies states with functionals. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster MonsterAction MonsterGriess GriessDictionary
open Canonical Canonical.ZhuTest Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
local notation "V" => VnatVOA
local notation "B" => MoonTwo
local notation "w" => VnatVOA.conformalVector
local notation "Q" => SimpleNat.natForm

local notation "o" => vnatConformalTwo

def form : LinearMap.BilinForm ℂ MoonTwo :=
  { toFun := fun x => (Q x.val).comp ((V).grading 2).subtype
    map_add' := by intros; apply LinearMap.ext; simp
    map_smul' := by intros; apply LinearMap.ext; simp }

theorem pair_eq (x y : MoonTwo) : form x y = Q x.val y.val := rfl

theorem pair_symm (x y : MoonTwo) : form x y = form y x := SimpleNat.natForm_symm _ _

theorem paired (x : MoonTwo) (h : ∀ y, form x y = 0) : x = 0 := by
  classical
  apply griessBasisC.repr.injective
  ext i
  rw [griessBasisC.repr.map_zero,Finsupp.zero_apply]
  let v := griessNat (bform.dualBasis bform_nondegenerate griessBasisQ i)
  have a (k) : form v (griessBasisC k) = if k = i then 2 else 0 := by
    rw [griessBasisC_apply]
    have t := natForm_dual_griessImage i k
    change form v (griessNat (griessBasisQ k)) = _ at t
    split <;> rename_i e <;> simpa [e] using t
  have t := (pair_symm v x).trans (h v)
  conv_lhs at t => rhs; rw [← griessBasisC.sum_repr x]
  rw [map_sum] at t
  simpa [a] using t

theorem pair_ext {x y : MoonTwo} (h : ∀ v, form x v = form y v) : x = y :=
  sub_eq_zero.mp (paired _ fun v => by rw [map_sub,LinearMap.sub_apply,h,sub_self])

theorem represents (f : Dual ℂ MoonTwo) : ∃ z, ∀ x, form z x = f x := by
  let _ := (V).finrank 2
  have inj : Function.Injective form := fun _ _ e => pair_ext fun x => LinearMap.congr_fun e x
  obtain ⟨z,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) («V» := MoonTwo)).symm).mp inj f
  exact ⟨z,LinearMap.congr_fun h⟩

theorem pair_unit (x : SpaceB) : form (griessNat x) o = (bform x griessIdentityVec : ℂ) := by
  have t := griessNat_form x griessIdentityVec
  rw [griessNat_griessIdentityVec,Submodule.coe_smul,map_smul,smul_eq_mul] at t
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) t

theorem unit_norm : form o o = 12 := by
  have t := pair_unit griessIdentityVec
  rw [griessNat_griessIdentityVec,map_smul,LinearMap.smul_apply,smul_eq_mul,bform_griessIdentityVec_self] at t
  norm_num at t
  linear_combination t/2

theorem two_dim : finrank ℂ MoonTwo = 196884 :=
  all_weight_two VnatVOA moon_good.2.1 moon_good.2.2
    (second_edge.stays (first_edge.stays initial24) _ rfl moon_good.1)

#print axioms represents
#print axioms unit_norm
end MonsterRoute.Involutions
