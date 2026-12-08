import CompareShell

/-! Moonshine belongs to the graph. The shortest walk and the minimum
number of copies are attained. The further assertions about all
endpoints and all first automorphisms have separate hypotheses. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster

namespace ZhuTest

theorem sixth_membership : sixthVector VnatVOA ∈ poleSpace VnatVOA := by
  obtain ⟨S⟩ := leech_lines_exist
  exact shell_relation (shell_equations S)

theorem trace_zero : energyTrace = 0 := trace_from_relation sixth_membership

theorem moon_dimension : Module.finrank ℂ (VOA.A VnatVOA) = 1 :=
  trace_iff_dimension.mp trace_zero

theorem moon_two : VnatVOA.grading 2 ≤ O VnatVOA :=
  dimension_two_iff.mp moon_dimension

end ZhuTest

theorem moon_modules : ModuleInputs := ZhuTest.moon_of_trace ZhuTest.trace_zero

theorem moon_rational : AdmissiblyRational VnatVOA := moon_modules.moonRat

theorem moon_holomorphic : Holomorphic VnatVOA := moon_modules.moonHol

theorem moon_good : Good (pack VnatVOA) := moon_modules.moon

theorem second_edge : Edge leechPoint 2 moonPoint := moon_modules.inversion

theorem shortest_walk :
    Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
    IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast characterOrders (30,2) :=
  attainment moon_modules

theorem remaining_route {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  ZhuTest.route_of_trace iso ZhuTest.trace_zero id coords

#print axioms ZhuTest.sixth_membership
#print axioms ZhuTest.trace_zero
#print axioms ZhuTest.moon_dimension
#print axioms ZhuTest.moon_two
#print axioms moon_modules
#print axioms moon_rational
#print axioms moon_holomorphic
#print axioms moon_good
#print axioms second_edge
#print axioms shortest_walk
#print axioms remaining_route
#check moon_rational
#check moon_holomorphic
#check shortest_walk
#check remaining_route
end MonsterRoute.Canonical
