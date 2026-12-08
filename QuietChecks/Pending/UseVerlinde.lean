import FusionLines
import VOA.Huang.GenusOneG1fSeparation
import VOA.Huang.VerlindeVacuumFusion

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
