import EveryReturn
import SearchCoverage
import AllPeriods

/-! No case distinction on the order, and no reverse-edge hypothesis. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

open Module

private theorem checked : CheckedPeriods := covers_periods PeriodSearch.exhausted

theorem primitive_lattice_eigenvalue
    (u : leech.carrier ≃ₗ[ℤ] leech.carrier) (iso : Lifts.Isometry u)
    (free : ∀ x, u x = x → x = 0) (b : Basis Axis ℤ leech.carrier)
    {a : ℂ} (pr : IsPrimitiveRoot a (orderOf u)) :
    ∃ x : Axis → ℂ, x ≠ 0 ∧ (complexMatrix b u).mulVec x = a • x :=
  lattice_eigenvalue_of_check checked u iso free b pr

theorem returns_iff
    {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y) (cy : Cyclic N e) :
    point Y = leechPoint ↔ reads_current a N :=
  return_by_check checked hy cy

theorem quiet_iff_no_reading
    {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y) (cy : Cyclic N e) :
    Y.quiet ↔ ¬ reads_current a N := by
  rw [← returns_iff hy cy,return_iff hy cy,not_not]

/-- On precisely the realized Moonshine symmetries for which the
first twist misses weight one, construct the reflection data. -/
def ReflectionCases : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
    ¬ reads_current g (orderOf g) → ∃ s : Sample g (orderOf g), CircleFields s

theorem reference_iff_reflection :
    OneReference ↔ ReflectionCases := by
  constructor
  · intro h g bound off real no
    obtain ⟨s,fit|f⟩ := h g bound off real
    · obtain ⟨Y,hy,e,cy⟩ := real
      have u := any_sample moon_good (Y := Y) cy s
      exact (no ((returns_iff hy cy).mp ((fits_iff hy leech_good u).mp fit))).elim
    exact ⟨s,f⟩
  intro h g bound off real
  by_cases t : reads_current g (orderOf g)
  · obtain ⟨Y,hy,e,cy⟩ := real
    obtain ⟨s,u⟩ := first_sample (Y := Y) cy
    exact ⟨s,Or.inl ((fits_iff hy leech_good u).mpr ((returns_iff hy cy).mpr t))⟩
  obtain ⟨s,f⟩ := h g bound off real t
  exact ⟨s,Or.inr f⟩

theorem full_of_reflections
    {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications) (m : ReflectionCases) : Goal G :=
  full_of_one iso l ((reference_iff_reflection).mpr m)

#print axioms primitive_lattice_eigenvalue
#check primitive_lattice_eigenvalue
#print axioms returns_iff
#check returns_iff
#print axioms quiet_iff_no_reading
#print axioms reference_iff_reflection
#print axioms full_of_reflections
#check full_of_reflections
end MonsterRoute.Canonical
