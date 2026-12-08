import Frontier
import VOA.Moonshine.AutFaithfulVnat

noncomputable section
namespace MonsterRoute
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

/-- The untwisted summand of the actual Moonshine module. -/
def inversionEmbedding : ExtendsFixed leechTheta VnatVOA where
  f := LinearMap.inl ℂ _ _
  inj := fun _ _ h => congrArg Prod.fst h
  conformal := rfl
  hom := by
    refine ⟨rfl,?_⟩
    intro u n v
    change (leechVOAPlus.smul u n v, (0 : TP)) = VnatVOA.smul (u,0) n (v,0)
    rw [VnatVOA_smul_inl,map_zero]

theorem moon_charge : VnatVOA.centralCharge = 24 :=
  (preserve inversionEmbedding VnatVOA_vacuum_ne_zero).trans leechVOA_centralCharge

theorem inversion_on_currents (x : leechVOA.grading 1) : leechTheta x = -x.val :=
  order_two_negates inversionEmbedding VnatVOA_grading_one leechTheta_sq x.property

#print axioms inversionEmbedding
#print axioms moon_charge
#print axioms inversion_on_currents
end MonsterRoute
