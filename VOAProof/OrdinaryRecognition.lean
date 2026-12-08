import OrdinaryRoute
import BranchDetection

/-! Discharge separation using the existing branch theorem. Only the
ordinary comparison over the two indicated fixed algebras remains. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem separates {n : ℕ} [NeZero n] (g : Aut leechVOA) (per : g^n=1) :
    Phases.Axis.Separates g n := by
  intro i j t M _ _ U L x ne agree
  by_contra diff
  exact ne (Branches.disjoint t.twist U leech_good.2.1.simple (NeZero.pos _) per diff L x agree)

theorem odd_from_fixed_comparison {g : Aut leechVOA} {n : ℕ} [NeZero n]
    (ord : orderOf g = n) (odd : Odd n) (plus : OrdinaryInput leechVOAPlus 2)
    (input : OrdinaryAt g n) : Recognized g :=
  odd_from_ordinary ord odd separates plus input

theorem three_from_fixed_comparison {g : Aut leechVOA} (ord : orderOf g = 3)
    (plus : OrdinaryInput leechVOAPlus 2) (input : OrdinaryAt g 3) : Recognized g :=
  odd_from_fixed_comparison ord ⟨1,rfl⟩ plus input

#print axioms separates
#print axioms odd_from_fixed_comparison
#print axioms three_from_fixed_comparison
end MonsterRoute.Canonical.Quartic
