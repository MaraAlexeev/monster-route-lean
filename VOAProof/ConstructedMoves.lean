import CanonicalRoute
import ShiftJacobi

/-! Both cyclic constructions satisfy the sector rule. Both endpoints
of the first move already belong to the graph. Membership of Moonshine
suffices for the second edge and for attainment of the two lower bounds. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Neighbour

theorem both_constructions :
    Cyclic 30 shiftEmbedding ∧ Cyclic 2 inversionEmbedding ∧ FinSym moonPoint :=
  ⟨shift_cyclic Li.shift_sectors,inversion_cyclic,moon_finite⟩

theorem first_edge : Edge (startAt 3) 30 leechPoint :=
  ⟨_,_,initial_good 3,leech_good,rfl,rfl,principalShift,shiftEmbedding,both_constructions.1⟩

theorem attainment (m : ModuleInputs) :
    Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
    IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast characterOrders (30,2) := by
  obtain ⟨c,l⟩ := exact_minima m Li.shift_sectors
  exact ⟨constructed m Li.shift_sectors,moon_finite,c,l,least_character_orders m Li.shift_sectors⟩

#print axioms both_constructions
#check both_constructions
#print axioms first_edge
#check first_edge
#print axioms attainment
#check attainment
end MonsterRoute.Canonical
