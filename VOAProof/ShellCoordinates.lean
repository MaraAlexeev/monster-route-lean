import QuarticBound
import ClassRoute

/-! Compare the orthogonal matrix acting on Leech coordinates
with the action on currents. Transposition acts by the inverse. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "J" => Fin (rank leech)
open VOA.AffineGeneral.LatticeLie Module Fractional Products
local notation "H" => leechVOA.grading 1
local notation "Λ" => leech.carrier
local notation "G" => Aut leechVOA

theorem current_coordinates :
    ∃ d : Basis J ℂ H, ∀ x, d.equivFun (integralCurrent x) = chargeCoord leech x := by
  let v (i : J) : H := ⟨heisSt leech i,heisSt_mem_gradingLatGen leech i⟩
  have exp (x : Λ) : ∑ i, chargeCoord leech x i • v i = integralCurrent x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (hSt_eq_sum leech x).symm
  let b := finBasisOfFinrankEq ℤ leech.carrier leech_rank
  obtain ⟨f,h,_⟩ := integral_basis b
  have top : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rw [← f.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [h,← exp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have dim : Fintype.card J = finrank ℂ H := by
    rw [finrank_eq_card_basis f,Fintype.card_fin,leech_rank]; rfl
  let d := basisOfTopLeSpanOfCardEqFinrank v top dim
  refine ⟨d,fun x => ?_⟩
  apply d.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply]
  simpa [d] using (exp x).symm

def signed (g : G) (z : ℤ) := z • (Lifts.action g).toLinearMap

theorem signed_iso (g : G) {z : ℤ} (hz : z*z=1) (x y : Λ) :
    leech.form (signed g z x) (signed g z y) = leech.form x y := by
  change leech.form (z • Lifts.image g x) (z • Lifts.image g y) = _
  rw [map_zsmul,map_zsmul,LinearMap.smul_apply,smul_smul,hz,one_smul,Lifts.pairing]

theorem signed_cancel (g : G) {z : ℤ} (hz : z*z=1) (x : Λ) :
    signed g z (signed g⁻¹ z x) = x := by
  change z • Lifts.action g (z • Lifts.action g⁻¹ x) = x
  rw [map_zsmul,smul_smul,hz,one_smul,map_inv]
  exact (Lifts.action g).apply_symm_apply x

theorem transpose_action (g : G) {z : ℤ} (hz : z*z=1) (x : Λ) :
    (matrixOf (signed g z))ᵀ *ᵥ chargeCoord leech x =
      chargeCoord leech (signed g⁻¹ z x) := by
  have t := oscMatrix_chargeCoord leech leech leech_posDef (signed g z) (signed g⁻¹ z x)
  rw [signed_cancel g hz] at t
  conv_lhs => rw [← t]
  rw [matrixOf,Matrix.mulVec_mulVec,oscMatrix_transpose_mul leech leech leech_posDef
    leech_posDef _ (signed_iso g hz),Matrix.one_mulVec]

def currentMap (g : G) : Module.End ℂ H := (currentAction g).toLieHom.toLinearMap

theorem signed_current (g : G) (z : ℤ) (x : Λ) :
    integralCurrent (signed g z x) = (z:ℂ) • currentMap g (integralCurrent x) := by
  change integralCurrent (z • Lifts.image g x) = _
  have e : currentMap g (integralCurrent x) = integralCurrent (Lifts.image g x) :=
    Subtype.ext (Lifts.on_current g x)
  rw [map_zsmul,e,Int.cast_smul_eq_zsmul]

theorem matrix_action (g : G) {z : ℤ} (hz : z*z=1) (d : Basis J ℂ H)
    (coord : ∀ x, d.equivFun (integralCurrent x) = chargeCoord leech x) :
    Matrix.toLin d d (symmPart (matrixOf (signed g z))) =
      ((z:ℂ)/2) • (currentMap g + currentMap g⁻¹) := by
  obtain ⟨f,h,_⟩ := integral_basis (finBasisOfFinrankEq ℤ leech.carrier leech_rank)
  apply f.ext
  intro i
  rw [h,Matrix.toLin_apply,← Basis.equivFun_symm_apply]
  let M := matrixOf (signed g z)
  have eq : symmPart M = (1/2 : ℂ) • (M + Mᵀ) := by
    ext a b
    change (M a b + M b a)/2 = (1/2 : ℂ) * (M a b + M b a)
    ring
  have c (x) : ⇑(d.repr (integralCurrent x)) = chargeCoord leech x := coord x
  rw [c,eq,Matrix.smul_mulVec,Matrix.add_mulVec,transpose_action g hz,
    show M = oscMatrix leech leech (signed g z) from rfl,oscMatrix_chargeCoord leech leech leech_posDef,← coord,← coord,
    map_smul,map_add,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    signed_current,signed_current,LinearMap.smul_apply,LinearMap.add_apply,← smul_add,smul_smul]
  congr 1
  ring

#print axioms matrix_action
end MonsterRoute.Canonical.Quartic
