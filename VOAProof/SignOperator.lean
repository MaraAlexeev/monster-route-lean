import SignEnergy
import SpinTrace

/-! On an arbitrary sign twist the weight-six pole reading is a
quadratic form on the Griess algebra. Its trace depends only on the
lowest energy, even though the reading was chosen on a single vector. -/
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

open Fractional
local notation "o" => vnatConformalTwo
local notation "tr" => LinearMap.trace ℂ MoonTwo
variable (s : Sample moonSign 2)
local notation "F" => value s

theorem sign_square : moonSign^2 = 1 := by rw [← sign_order,pow_orderOf_eq_one]

theorem sign_off {d x} (hx : x ∈ (V).grading d) (odd : moonSign x = -x) : F x = 0 := by
  rw [eval s hx,s.twist.support 1 x (Twist.odd_eigen odd) _ (by norm_num; omega)]
  simp

theorem mixed_zero (a b : MoonTwo) (ha : moonSign a.val = -a.val) (hb : moonSign b.val = b.val)
    (k : ℤ) : F ((V).smul a.val k b.val) = 0 := by
  apply sign_off s ((V).smul_mem_grading a.property b.property k)
  rw [moonSign.map_smul',ha,hb]
  rw [← neg_one_smul ℂ a.val,PreVertexAlgebra.smul_smul_left,neg_one_smul]

theorem pole_pair (x : MoonTwo) :
    F (pole VnatVOA x.val x.val) =
      F ((V).smul (oddPart x).val 3 x.val) / 512 -
      F ((V).smul (oddPart x).val 1 x.val) / 128 := by
  let a := oddPart x
  let b := x-a
  have ha : moonSign a.val = -a.val := by
    rw [show a.val = _ from odd_val x]
    exact Prod.ext (neg_zero.symm) rfl
  have hb : moonSign b.val = b.val := by
    change moonSign (x.val - (oddPart x).val) = x.val - (oddPart x).val
    rw [odd_val]
    change (x.val.1 - 0,-(x.val.2-x.val.2)) = _
    apply Prod.ext <;> simp
  have e := even_pole s sign_square b.property x.property hb
  have t := odd_pole s sign_square VnatVOA_grading_one a.property ha
  have add : x.val = a.val + b.val := congrArg Subtype.val (show x = a + b by unfold b; abel)
  have p (k : ℤ) : F ((V).smul x.val k x.val) =
      F ((V).smul a.val k x.val) + F ((V).smul b.val k x.val) := by
    exact (congrArg (fun z => F ((V).smul z k x.val)) add).trans (by rw [PreVertexAlgebra.smul_add_left,map_add])
  have r (k : ℤ) : F ((V).smul a.val k x.val) = F ((V).smul a.val k a.val) := by
    rw [add,PreVertexAlgebra.smul_add_right,map_add,mixed_zero s a b ha hb,add_zero]
  change _ = F ((V).smul a.val 3 x.val) / 512 - F ((V).smul a.val 1 x.val) / 128
  simp only [pole,map_add,map_smul,smul_eq_mul,p,r] at e t ⊢
  linear_combination e + t

def correction (z : MoonTwo) : End ℂ MoonTwo :=
  (1/512:ℂ) • oddPart - (1/128:ℂ) • (times z).comp oddPart

theorem correction_kill (z : MoonTwo) : correction z o = 0 := by
  have eq : oddPart o = 0 := by
    apply Subtype.ext
    rw [odd_val]
    rfl
  simp [correction,eq]

theorem operator_exists : ∃ D : End ℂ MoonTwo, D o = 0 ∧ tr D = 192 - 128*s.w ∧
    ∀ x : MoonTwo, form (D x) x = F (pole VnatVOA x.val x.val) := by
  obtain ⟨z,h⟩ := represents ((value s).comp ((V).grading 2).subtype)
  change ∀ x : MoonTwo, form z x = F x.val at h
  refine ⟨correction z,correction_kill z,?_,fun x => ?_⟩
  · rw [correction,map_sub,map_smul,map_smul,odd_trace,odd_product,h,
      show (o).val = w from rfl,read_energy,smul_eq_mul,smul_eq_mul]
    ring
  have a : form (times z (oddPart x)) x = F ((V).smul (oddPart x).val 1 x.val) := by
    rw [← show (times (oddPart x) x).val = (V).smul (oddPart x).val 1 x.val from rfl,← h]
    change Q ((V).smul z.val 1 (oddPart x).val) x.val = Q z.val ((V).smul (oddPart x).val 1 x.val)
    have gr (y : MoonTwo) : y.val ∈ gradingNat 2 := by rw [← VnatVOA_grading]; exact y.property
    rw [vnat_smul_one_comm (gr z) (gr _),natForm_smul_one_adjoint (gr _)]
  rw [pole_pair s,GriessAut.griessForm_spec VnatVOA_vacuum_ne_zero,griessForm_eq_natForm,
    map_smul,read_vac,smul_eq_mul,mul_one]
  simp only [correction,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,a,pair_eq]
  ring

#print axioms operator_exists
end MonsterRoute.Involutions
