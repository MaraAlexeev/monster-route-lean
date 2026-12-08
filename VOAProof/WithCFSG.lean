import CanonicalRoute
import MoonshineCFSG.MoonshineLRCFSGBridge

/-! Optional target, built in LeanVOA's separate MoonshineCFSG environment.
It should only be counted as verified after running verify.sh with cfsg. -/
namespace MonsterRoute
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

theorem monster_group : Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) :=
  ⟨ConwayNorton.monsterEquivAutVnat'⟩

/-- The concrete fixed-algebra chain with the named group. This uses no
route classification or orbifold admissibility input. The CFSG import is
required to check this file. -/
theorem chain_with_monster :
    orderOf principalShift = 30 ∧ Nonempty (ExtendsFixed principalShift leechVOA) ∧
    orderOf leechTheta = 2 ∧ Nonempty (ExtendsFixed leechTheta VnatVOA) ∧
    Module.finrank ℂ (VnatVOA.grading 2) = 196884 ∧
    Finite (Aut VnatVOA) ∧ Nonempty (MonsterGriess.AutO ≃* Aut VnatVOA) :=
  ⟨shift_period,⟨Neighbour.shiftEmbedding⟩,inversion_period,⟨inversionEmbedding⟩,
    VnatVOA_finrank_two,ConwayNorton.M8.finite_autVnat,monster_group⟩

theorem route_with_monster {T : Type} (d : Family T (pack VnatVOA))
    (h : Frontier d inversionEmbedding) : Optimum d MonsterGriess.AutO :=
  route_with_group d h monster_group

theorem canonical_route_with_monster
    (members : Canonical.ModuleInputs) (shift : Canonical.ShiftSectors)
    (reconstruct : Canonical.VertexReconstruction) (id : Canonical.QuietIdentifications)
    (coords : Canonical.Coordinates) : Canonical.Goal MonsterGriess.AutO :=
  Canonical.route monster_group members shift reconstruct id coords

#print axioms canonical_route_with_monster
#check canonical_route_with_monster
#print axioms monster_group
#print axioms chain_with_monster
#print axioms route_with_monster
#check route_with_monster
end MonsterRoute
