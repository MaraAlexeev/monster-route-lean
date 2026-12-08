import OrdinaryTensor
import UngradedRecognition
import LeechWindow

/-! The general ordinary comparison for strongly finite VOAs would
suffice. Only two fixed theories in that class are used. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem plus_finite : StronglyFinite leechVOAPlus := by
  have sq : leechTheta^2 = 1 := by rw [← inversion_cyclic.2.1,pow_orderOf_eq_one]
  exact CyclicFinite.strong_copy (Reflection.original _) leech_good.2.1.toStronglyFinite
    (by decide : 0 < 2) sq

def ComparisonAt (g : Aut leechVOA) (n : ℕ) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → Ordinary.HasCorrespondence (fixedTheory (g*h))

theorem odd_by_comparison {g : Aut leechVOA} {n : ℕ} [NeZero n]
    (ord : orderOf g = n) (odd : Odd n) (plus : Ordinary.HasCorrespondence leechVOAPlus)
    (input : ComparisonAt g n) : Recognized g := by
  refine odd_from_ungraded ord odd (ungraded_of_tensor plus_finite.simple plus.tensor) ?_
  intro h c o b a
  have per : (g*h)^(2*n) = 1 := (congrArg (fun k : ℕ => (g*h)^k) a.2.1.symm).trans (pow_orderOf_eq_one _)
  exact ungraded_of_tensor (old_strong per).simple (input h c o b a).tensor

def StrongComparison : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Module ℂ D] (W : VertexOperatorAlgebra D),
    StronglyFinite W → Ordinary.HasCorrespondence W

theorem odd_by_strong {g : Aut leechVOA} {n : ℕ} [NeZero n]
    (ord : orderOf g = n) (odd : Odd n) (T : StrongComparison) : Recognized g := by
  refine odd_by_comparison ord odd (T _ plus_finite) ?_
  intro h _ _ _ a
  have per : (g*h)^(2*n) = 1 := (congrArg (fun k : ℕ => (g*h)^k) a.2.1.symm).trans (pow_orderOf_eq_one _)
  exact T _ (old_strong per)

theorem three_by_strong {g : Aut leechVOA} (ord : orderOf g = 3)
    (T : StrongComparison) : Recognized g :=
  odd_by_strong ord ⟨1,rfl⟩ T

#print axioms odd_by_comparison
#print axioms odd_by_strong
#print axioms three_by_strong
end MonsterRoute.Canonical.Quartic
