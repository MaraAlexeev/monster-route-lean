import OrdinaryCharge
noncomputable section
namespace MonsterRoute.AxisClass.Spin
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine VOA.Moonshine.Nondeg
open VOA.Moonshine.InvForm HeisenbergN MvPolynomial
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open VOA.Moonshine.AutMonster VOA.Moonshine.SigmaTop VOA.Moonshine.TrialityTw
open VOA.Moonshine.GriessDictionary VOA.Moonshine.MonsterGriess
open VOA.Moonshine.MonsterGriess.Spin

theorem Ubar_qP (a b : Fin (rank leech)) : Ubar (qP a b) = qP a b := by
  apply Subtype.ext
  change latBar leech (qL a b) = qL a b
  unfold qL
  rw [quadSt_eq,← latStateGen,latBar_state,chSign_zero,one_smul,
    polyBar_mul,polyBar_X,polyBar_X]

theorem Ubar_mat (M : Matrix (Fin 24) (Fin 24) ℚ) :
    Ubar (matDict M) = matDict M := by
  rw [matDict_apply,conwayQuad,LinearMap.comp_apply,frameQuad_apply,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smulₛₗ,Ubar_qP]
  congr 1
  simp [conwayToFrame_apply,Matrix.mul_apply,conwayFrame,axiomToConway,charge_real,map_ofNat]

theorem Ubar_short (x : SpaceX) :
    Ubar (shortDict fullShortSign x) = shortDict fullShortSign x := by
  rw [shortDict_apply,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smulₛₗ,map_mul,map_ratCast,Ubar_frameX0,smul_smul,
    mul_assoc,mul_comm (conj _),short_conj]

theorem Ubar_untwisted (u : SpaceB) :
    Ubar (untwistedDict fullShortSign u) = untwistedDict fullShortSign u := by
  rw [untwistedDict_apply,map_add,Ubar_mat,Ubar_short]

#print axioms Ubar_untwisted
end MonsterRoute.AxisClass.Spin
