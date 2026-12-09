import UseOrdinary
import SharpFromAxes
import VOA.Huang.GenusOneG1fSeparation

/-! The group, the family and the genus-one result in one environment.
Only cyclic fixed-algebra rationality is an argument. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Subdivision

theorem monster_of_regular (reg : RegularInputs) : Goal MonsterGriess.AutO :=
  goal_of_regular_eigen AxisClass.exact_group reg VOA.Huang.GenusOneG1f.fusionEigenInput_holds

#check monster_of_regular
#print axioms monster_of_regular
end MonsterRoute.Canonical
