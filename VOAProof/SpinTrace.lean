import MoonPairing

/-! Trace of Griess multiplication on the negative part of the
defining involution. Compute first in the rational model, then
transport through the rational and complex Griess bases. -/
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

open MonsterGriess.Parity
local notation "o" => vnatConformalTwo
local notation "tr" => LinearMap.trace ℂ MoonTwo

theorem spin_trace (u : SpaceB) :
    LinearMap.trace ℚ SpaceW (Lw u) = 16384 * bform u griessIdentityVec := by
  have h : bform u griessIdentityVec = (MonsterGriess.Am u).trace :=
    ConwayNorton.M8.commutF_bform_identity u
  rw [h,Lw_eq,map_add,map_sum,trace_lr,trace_one_spin]
  simp only [map_smul,trace_lr,trace_Rmat,zero_mul,smul_zero,Finset.sum_const_zero,add_zero]
  rw [MA,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  norm_num
  ring

theorem trace_transport (f : End ℚ SpaceB) (t : End ℂ MoonTwo)
    (h : ∀ x, t (griessNat x) = griessNat (f x)) :
    tr t = (LinearMap.trace ℚ SpaceB f : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace _ griessBasisC,LinearMap.trace_eq_matrix_trace _ griessBasisQ]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,griessBasisC_apply,h,
    griessBasisC_repr_griessNat,Rat.cast_sum]

def oddPart : End ℂ MoonTwo :=
  (2:ℂ)⁻¹ • (LinearMap.id - (GriessAut.autRestrict moonSign 2).toLinearMap)

theorem odd_val (x : MoonTwo) : (oddPart x).val = (0,x.val.2) := by
  change (2:ℂ)⁻¹ • (x.val - (x.val.1,-x.val.2)) = _
  apply Prod.ext
  · simp
  simp only [Prod.smul_snd,Prod.snd_sub,sub_neg_eq_add,← two_smul ℂ,smul_smul,
    inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem odd_rat (x : SpaceB) : oddPart (griessNat x) = griessNat (inWₗ (projW x)) := by
  apply Subtype.ext
  change _ = (griessNat (spinBlock x.2.2)).val
  rw [odd_val,griessNat_coe,griessNat_coe,untwistedDict_spinBlock,spinBlock_snd_snd]

def times : MoonTwo →ₗ[ℂ] End ℂ MoonTwo where
  toFun x :=
    { toFun := fun y => (V).griessMul x y
      map_add' := by intros; apply Subtype.ext; simp [griessMul,PreVertexAlgebra.smul_add_right]
      map_smul' := by intros; apply Subtype.ext; simp [griessMul,PreVertexAlgebra.smul_smul_right] }
  map_add' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; simp [griessMul,PreVertexAlgebra.smul_add_left]
  map_smul' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; simp [griessMul,PreVertexAlgebra.smul_smul_left]

theorem odd_product (z : MoonTwo) : tr ((times z).comp oddPart) = 16384 * form z o := by
  let f : Dual ℂ MoonTwo := {
    toFun := fun x => tr ((times x).comp oddPart)
    map_add' := by intros; rw [map_add,LinearMap.add_comp,map_add]
    map_smul' := by intros; rw [map_smul,LinearMap.smul_comp,map_smul]; rfl }
  have e : f = (16384:ℂ) • form o := by
    apply griessBasisC.ext
    intro i
    rw [griessBasisC_apply,LinearMap.smul_apply,pair_symm,pair_unit]
    let x := griessBasisQ i
    change tr ((times (griessNat x)).comp oddPart) = 16384 * _
    rw [trace_transport ((gmul x ∘ₗ inWₗ) ∘ₗ projW) _ (by
      intro y
      rw [LinearMap.comp_apply,odd_rat,LinearMap.comp_apply,LinearMap.comp_apply,griessNat_gmul]
      rfl),LinearMap.trace_comp_comm']
    change (LinearMap.trace ℚ SpaceW (Lw x) : ℂ) = _
    rw [spin_trace]
    push_cast
    rfl
  exact (LinearMap.congr_fun e z).trans (by rw [LinearMap.smul_apply,pair_symm,smul_eq_mul])

theorem odd_trace : tr oddPart = 98304 := by
  have h : (times o).comp oddPart = (2:ℂ) • oddPart := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (V).L_zero_grading _ (oddPart x).property
  have e := odd_product o
  rw [h,map_smul,smul_eq_mul,unit_norm] at e
  linear_combination e/2

#print axioms odd_product
#print axioms odd_trace
end MonsterRoute.Involutions
