import CanonicalRoute
import ZhuDimension

/-! Two sufficient tests for the remaining Moonshine membership
conditions. Neither test is assumed by the graph definition. -/
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster Neighbour

theorem moon_finite_test :
    ∃ N : ℕ, (∀ n : ℤ, N ≤ n → VnatVOA.grading n ≤ O₂ VnatVOA) ∧
      ((∀ n : ℤ, 0 < n → n < N → VnatVOA.grading n ≤ O VnatVOA) → ModuleInputs) := by
  obtain ⟨N,cut,h⟩ := ZhuTest.finite_test VnatVOA_isSimple moon_cofinite
  exact ⟨N,cut,fun t => ⟨(h t).1,(h t).2⟩⟩

theorem moon_of_dimension (d : Module.finrank ℂ (VOA.A VnatVOA) = 1) : ModuleInputs := by
  obtain ⟨r,h⟩ := ZhuTest.both VnatVOA_isSimple
    ((ZhuTest.dimension_iff VnatVOA_vacuum_ne_zero).mp d)
  exact ⟨r,h⟩

theorem route_of_dimension {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (d : Module.finrank ℂ (VOA.A VnatVOA) = 1) (shift : ShiftSectors)
    (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  route iso (moon_of_dimension d) shift id coords

#print axioms moon_finite_test
#check moon_finite_test
#print axioms moon_of_dimension
#print axioms route_of_dimension
#check route_of_dimension
end MonsterRoute.Canonical
