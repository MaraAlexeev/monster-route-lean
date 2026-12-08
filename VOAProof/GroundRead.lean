import GroundCosets
import Inversion
import VOA.Moonshine.TFormLattice

/-! Read a ground operator of the known twist in the extraspecial
algebra. Its basis is indexed by the charge modulo twice the lattice. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.LatGen VOA.Moonshine VOA.IntegralLattice HeisenbergN Module
open scoped TensorProduct
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
local notation "L" => leech
local notation "V" => leechVOA
local notation "e" => latChargeGen leech
local notation "bigr" => bigradα leech
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "word" => wordStateLatGen leech
local notation "deg" => wordDegLatGen leech
open VOA.Moonshine.Extraspecial VOA.Moonshine.LatticeTwisted VOA.TwistedHeisenberg VOA.TwistedSector
local notation "U" => leechTwistedModule
local notation "G" => (leechTwistedModule.weight (3/2))
local notation "D" => alg (cocMat leech)
local notation "R" => (Fin leech.bRank → ZMod 2)
set_option backward.isDefEq.respectTransparency false

theorem known_bottom : Bottom U (3/2) := by
  intro v hv
  obtain ⟨n,rfl⟩ := spectrum v hv
  simp
  positivity

theorem theta_sq : leechTheta^2 = 1 := (pow_two _).trans leechTheta_sq

theorem vac_mem (t : leechT) : vacT 24 ⊗ₜ[ℂ] t ∈ G := by
  have h := piece 0
  norm_num at h
  rw [h]
  exact tmul_mem_twGrading _ _ (vacT_mem_gradingT 24) _

def groundIn : leechT →ₗ[ℂ] G where
  toFun t := ⟨_,vac_mem t⟩
  map_add' _ _ := Subtype.ext (TensorProduct.tmul_add _ _ _)
  map_smul' _ _ := Subtype.ext (TensorProduct.tmul_smul _ _ _)

def readSpin : End ℂ G →ₗ[ℂ] End ℂ leechT where
  toFun f := (coefficient 0).comp ((G).subtype.comp (f.comp groundIn))
  map_add' f g := by ext t; simp
  map_smul' c f := by ext t; simp

def decode : End ℂ G →ₗ[ℂ] D :=
  (repEquiv _ (isUnit_det_cocMat L leech_even leech_isUnit_det_gramMat)).symm.toLinearMap.comp readSpin

def factor (a : leech.carrier) : ℂ := (2:ℂ) ^ (-(leech.form a a))

theorem factor_ne (a) : factor a ≠ 0 := zpow_ne_zero _ two_ne_zero

/-- Make the additive group underlying a weight-space endomorphism ring
available without unfolding the particular twisted module. -/
scoped instance weightEndGroup {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V' : VertexOperatorAlgebra A} {g : Aut V'} (T : TwistedModule g 2 M) (w : ℂ) :
    AddCommGroup (End ℂ (T.weight w)) := LinearMap.addCommGroup
theorem decode_charge (a) :
    decode (groundValue (N := End ℂ G) (zeroMode U (3/2)) a) = factor a • algBasis (cocMat L) (red L a) := by
  have spin : readSpin (groundValue (N := End ℂ G) (zeroMode U (3/2)) a) =
      factor a • eT L leech_even leech_isUnit_det_gramMat a := by
    apply LinearMap.ext
    intro t
    let y := eT L leech_even leech_isUnit_det_gramMat a t
    have m : (U).YM (e a) (2 * wt a - 2) (groundIn t).val = factor a • (groundIn y).val := by
      rw [two_halfNorm L leech_even]
      exact leechTwistedModule_echg_vac a t
    change coefficient 0 (internalProjTo (U).isInternal (3/2)
      ((U).YM (e a) (2 * wt a - 2) (groundIn t).val)).val = factor a • y
    rw [m,map_smul,internalProjTo_coe,Submodule.coe_smul_of_tower,map_smul]
    change factor a • coefficient 0 (vacT 24 ⊗ₜ[ℂ] y) = _
    simp [coefficient_pure,vacT]
  rw [decode,LinearMap.comp_apply,spin,map_smul,← eA_eq_algBasis]
  exact congrArg (fun x => factor a • x)
    ((repEquiv _ (isUnit_det_cocMat L leech_even leech_isUnit_det_gramMat)).symm_apply_apply _)

theorem known_ne (a) : groundValue (N := End ℂ G) (zeroMode U (3/2)) a ≠ 0 := by
  intro z
  have t := decode_charge a
  rw [z,map_zero] at t
  exact smul_ne_zero (factor_ne a) ((algBasis (cocMat L)).ne_zero _) t.symm

#print axioms decode_charge
end MonsterRoute.Twist
