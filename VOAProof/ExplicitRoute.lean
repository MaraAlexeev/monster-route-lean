import WeightTwoTest
import ShiftRealization

/-! Collect the outstanding hypotheses of the construction in one
theorem, keeping the graph and goal unchanged. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster Neighbour

theorem explicit_route {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (two : VnatVOA.grading 2 ≤ O VnatVOA)
    (jac : ∀ i : ℕ, 0 < i → i < 30 →
      TwistedJacobi (principalShift ^ i) 30 (Li.fields (30-i)))
    (glue : ∀ i : ℕ, 0 < i → i < 30 → Li.Gluing i)
    (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  ZhuTest.route_of_two iso two (Li.sectors jac glue) id coords

#print axioms explicit_route
#check explicit_route
end MonsterRoute.Canonical
