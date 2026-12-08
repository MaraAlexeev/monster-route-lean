import WeightTwoTest
import ConstructedMoves

/-! The graph and its goal are unchanged. The remaining membership
question has a sufficient test in one grade of one concrete VOA. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster Neighbour

theorem attain_of_two (two : VnatVOA.grading 2 ≤ O VnatVOA) :
    Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
    IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast characterOrders (30,2) :=
  attainment (ZhuTest.moon_of_two two)

theorem explicit_route {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (two : VnatVOA.grading 2 ≤ O VnatVOA)
    (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  ZhuTest.route_of_two iso two Li.shift_sectors id coords

#print axioms attain_of_two
#check attain_of_two
#print axioms explicit_route
#check explicit_route
end MonsterRoute.Canonical
