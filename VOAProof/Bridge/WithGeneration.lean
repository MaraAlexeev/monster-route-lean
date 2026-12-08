import InversionUnique
import MoonshineCFSG.MoonshineLRMonsterHeadline

/-! The route and the independent rational model, compiled against
LeanVOA's CFSG-compatible imports. Here generation is explicit. The
last adapter supplies the generation proof from the CFSG library. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

/-- All minima and the group at the unique optimal destination. -/
def SharpMonster : Prop :=
  Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
  IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast orders (30,2) ∧
  ∀ a x y, Edge (startAt 3) a x → Edge x 2 y → FinSym y →
    30 ≤ a ∧ x = leechPoint ∧ y = moonPoint ∧ HasGroup y MonsterGriess.AutO

theorem sharp_of_generation (gen : ConwayNorton.GmatEqAutO) : SharpMonster := by
  obtain ⟨p,f,c,l,o⟩ := sharp_route
  refine ⟨p,f,c,l,o,fun a x y s t fin => ?_⟩
  obtain ⟨n,h,k⟩ := optimal_destination s t fin
  exact ⟨n,h,k,optimal_group ⟨ConwayNorton.monsterEquivAutVnat gen⟩ s t fin⟩

theorem full_of_generation (gen : ConwayNorton.GmatEqAutO)
    (h : FurtherNeighbors) : Goal MonsterGriess.AutO :=
  full_of_neighbors ⟨ConwayNorton.monsterEquivAutVnat gen⟩ h

#print SharpMonster
#print axioms sharp_of_generation
#check sharp_of_generation
#print axioms full_of_generation
#check full_of_generation
end MonsterRoute.Canonical
