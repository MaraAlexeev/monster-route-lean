import PrimeBoxes
import CyclicDescent

/-! Close the C₂ premise using cyclic descent for actual fixed copies.
The remaining hypotheses concern cyclic spectra and extensions, the
ordinary mirror and current inputs, and the group identification. -/
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster
set_option synthInstance.maxSize 4096

theorem fixed_cofinite : FixedCofinite := by
  intro X hx g p hp ord
  exact CyclicFinite.fixed hx.2.1.simple hx.2.1.c2Cofinite hp.pos
    (show g^p = 1 by rw [← ord,pow_orderOf_eq_one])

theorem detours {D : Data} {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (spec : PrimeSpectrum) (st : SplitTheory (WithClasses D))
    (mirror : Reflection D) (current : Current D) : Goal G :=
  current_goal iso spec st mirror current fixed_cofinite

theorem from_boxes {D : Data} {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (spec : PrimeSpectrum) (boxes : Boxes D) (cl : Classification D)
    (mirror : Reflection D) (current : Current D) : Goal G :=
  boxes_goal iso spec boxes cl mirror current fixed_cofinite

#print axioms from_boxes
#print axioms fixed_cofinite
#print axioms detours
end MonsterRoute.Canonical.Subdivision
