import OrdinaryRecognition
import UngradedInput
import GeneratorSectors

/-! The remaining input is ordinary tensor comparison on the two
fixed VOAs, including ordinary ungraded extension multiplication. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem occupied_all (n : ℕ) [NeZero n] : Occupied n := by
  intro Y h z ord i
  exact Branches.every_phase h.2.1.simple (NeZero.pos n) ord (primitive (NeZero.pos n)) i.val

def UngradedAt (g : Aut leechVOA) (n : ℕ) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → UngradedInput (fixedTheory (g*h))

theorem odd_from_ungraded {g : Aut leechVOA} {n : ℕ} [NeZero n]
    (ord : orderOf g = n) (odd : Odd n) (plus : UngradedInput leechVOAPlus)
    (input : UngradedAt g n) : Recognized g :=
  odd_from_fixed_comparison ord odd (from_ungraded (occupied_all 2) plus)
    (fun h c o b a => from_ungraded (occupied_all (2*n)) (input h c o b a))

theorem three_from_ungraded {g : Aut leechVOA} (ord : orderOf g = 3)
    (plus : UngradedInput leechVOAPlus) (input : UngradedAt g 3) : Recognized g :=
  odd_from_ungraded ord ⟨1,rfl⟩ plus input

#print axioms odd_from_ungraded
#print axioms three_from_ungraded
end MonsterRoute.Canonical.Quartic
