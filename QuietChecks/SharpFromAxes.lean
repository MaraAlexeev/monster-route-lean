import WithGeneration
import ActualLift

/-! The optimum and the full group at its destination. The separate
matrix generation theorem is unnecessary for this conclusion. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster

theorem sharp_from_axes : SharpMonster := by
  obtain ⟨p,f,c,l,o⟩ := sharp_route
  refine ⟨p,f,c,l,o,fun a x y s t fin => ?_⟩
  obtain ⟨n,h,k⟩ := optimal_destination s t fin
  exact ⟨n,h,k,optimal_group AxisClass.exact_group s t fin⟩

#print axioms AxisClass.exact_group
#print axioms sharp_from_axes
end MonsterRoute.Canonical
