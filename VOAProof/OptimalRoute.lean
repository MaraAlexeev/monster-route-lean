import UnrestrictedOrder
import MoonAttainment

/-! Sharp minima on the full quotient graph. Endpoint recognition and
the identification with the independently defined group are separated
from the existence and optimality conclusions. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

theorem first_order_bound {n} (e : Edge (startAt 3) n leechPoint) : 30 ≤ n := by
  obtain ⟨g,o,⟨j⟩⟩ := e.both.1
  have pos : 0 < orderOf g := by have := e.order; omega
  rw [← o]
  exact Periodic.unrestricted_order pos j

theorem optimal_pair {a b x y}
    (s : Edge (startAt 3) a x) (t : Edge x b y) (fin : FinSym y) :
    x = leechPoint ∧ 30 ≤ a ∧ 2 ≤ b := by
  have eq := middle_leech s t fin
  exact ⟨eq,first_order_bound (eq ▸ s),t.order⟩

/-- All successful two-move order pairs, ordered componentwise. -/
def orders : Set (ℕ × ℕ) :=
  {o | ∃ x y, Edge (startAt 3) o.1 x ∧ Edge x o.2 y ∧ FinSym y}

theorem least_orders : IsLeast orders (30,2) := by
  refine ⟨⟨leechPoint,moonPoint,first_edge,second_edge,moon_finite⟩,?_⟩
  rintro ⟨a,b⟩ ⟨x,y,s,t,fin⟩
  exact (optimal_pair s t fin).2

theorem sharp_route :
    Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
    IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast orders (30,2) :=
  ⟨shortest_walk.1,moon_finite,shortest_walk.2.2.1,shortest_walk.2.2.2.1,least_orders⟩

theorem route_of_identifications {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (id : QuietIdentifications) : Goal G := by
  refine ⟨⟨sharp_route.1,moon_finite⟩,fun _ _ _ => copies_bound,?_,
    fun _ _ _ _ => optimal_pair⟩
  intro ns y p fin
  have eq := endpoint_unique id p fin
  exact ⟨eq,eq.symm ▸ (show HasGroup moonPoint G from group_iff.mpr iso),
    minimum_length_bound p fin⟩

#print axioms first_order_bound
#print axioms optimal_pair
#print axioms least_orders
#print axioms sharp_route
#check sharp_route
#print axioms route_of_identifications
#check route_of_identifications
end MonsterRoute.Canonical
