import UseOrdinary
import UseRows
import FusionLines

/-! Apply the genus-one theorem to the route and to the earlier
formulation on an additively indexed family. -/
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster

theorem goal_of_regular {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) : Goal G :=
  goal_of_regular_eigen iso reg VOA.Huang.GenusOneG1f.fusionEigenInput_holds

#print axioms goal_of_regular
end MonsterRoute.Canonical.Subdivision

namespace MonsterRoute.Fusion
open VOA

theorem huangAt {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [AddCommGroup J] : HuangAt U J := by
  intro D nice law irr full vac
  exact ⟨VOA.Huang.VerlindeEigen.famFusion_vac_right D irr 0 vac,
    VOA.Huang.VerlindeVacuum.vacuumFusionInput A U nice _ D law irr full 0 vac,
    VOA.Huang.GenusOneG1f.fusionEigenInput_holds A U nice _ D law irr full 0 vac⟩

#print axioms VOA.Huang.GenusOneG1f.fusionEigenInput_holds
#print axioms VOA.Huang.VerlindeVacuum.vacuumFusionInput
#print axioms huangAt
end MonsterRoute.Fusion
