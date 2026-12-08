import FrameEnergy
import LineTrace
import NeutralSix

/-! All rank-one inputs are discharged. A single scalar remains for
attainment. Absence of invariant primaries through weight six would
suffice to evaluate it. The graph itself is unchanged. -/
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine AutMonster VOA.Classification.COne
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096

theorem lines_checked : LineTest := by
  let : FiniteDimensional ℂ (VOA.A VnatVOA) :=
    finiteDimensional_A_of_C2Cofinite VnatVOA moon_cofinite
  intro m hm small
  have h : 2 ≤ m := by omega
  intro _ f
  exact (line_trace m hm h f).2

theorem axes_checked : RationalEnergy (V2mPlus 4 (by decide)) := by
  intro M _ _ _ f
  exact (line_trace 4 (by decide) (by decide) f).1

theorem moon_energy_rational : RationalEnergy VnatVOA := rational_of_axes axes_checked

theorem trace_iff_dimension :
    energyTrace = 0 ↔ Module.finrank ℂ (VOA.A VnatVOA) = 1 :=
  (trace_criterion lines_checked).trans dimension_two_iff.symm

theorem trace_from_relation (six : sixthVector VnatVOA ∈ poleSpace VnatVOA) :
    energyTrace = 0 := trace_of_sixth axes_checked six

theorem trace_from_invariants (h : NoFixedPrimary VnatVOA) : energyTrace = 0 :=
  trace_from_relation (orbit_six h)

theorem moon_of_trace (h : energyTrace = 0) : ModuleInputs :=
  moon_of_dimension (trace_iff_dimension.mp h)

theorem attain_of_trace (h : energyTrace = 0) :
    Path (startAt 3) [30,2] moonPoint ∧ FinSym moonPoint ∧
    IsLeast counts 3 ∧ IsLeast lengths 2 ∧ IsLeast characterOrders (30,2) :=
  attainment (moon_of_trace h)

theorem route_of_trace {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : energyTrace = 0) (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  explicit_route iso ((trace_criterion lines_checked).mp h) id coords

#print axioms lines_checked
#print axioms moon_energy_rational
#print axioms trace_iff_dimension
#check trace_iff_dimension
#print axioms trace_from_invariants
#check trace_from_invariants
#print axioms moon_of_trace
#print axioms attain_of_trace
#check attain_of_trace
#print axioms route_of_trace
#check route_of_trace
end MonsterRoute.Canonical.ZhuTest
