import UseLogarithmic
import UseOrdinary
import VOA.Huang.GenusOneG1fSeparation

/-! All finite paths from three copies. The group comparison is separate. -/
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster

theorem all_turns {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA)) : Goal G :=
  goal_of_regular_eigen iso (fun _ g hx finite => CyclicFinite.cyclic_regular g finite hx.2.1)
    VOA.Huang.GenusOneG1f.fusionEigenInput_holds

#print axioms all_turns
end MonsterRoute.Canonical.Subdivision
