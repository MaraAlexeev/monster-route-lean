import AllTurns
import SharpFromAxes

/-! The group in both conclusions is the automorphism group of the
specified rational Griess algebra. The second conclusion also treats
paths of arbitrary length from three copies. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster

theorem monster_goal : Goal MonsterGriess.AutO :=
  Subdivision.all_turns AxisClass.exact_group

theorem sharp_and_arbitrary : SharpMonster ∧ Goal MonsterGriess.AutO :=
  ⟨sharp_from_axes, monster_goal⟩

#print Goal
#print SharpMonster
#check monster_goal
#print axioms monster_goal
#print axioms sharp_and_arbitrary
end MonsterRoute.Canonical
