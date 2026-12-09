import VacuumRows
import VOA.Huang.GenusOneG1fSeparation

/-! Apply the upstream genus-one theorem. Both vacuum identities
have already been applied to the pinned family in VacuumRows. -/
namespace MonsterRoute.Fusion
open VOA

theorem rowHuang {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [Zero J] :
    RowHuang U J :=
  rows_of_eigen VOA.Huang.GenusOneG1f.fusionEigenInput_holds U J

#print axioms rowHuang
end MonsterRoute.Fusion
