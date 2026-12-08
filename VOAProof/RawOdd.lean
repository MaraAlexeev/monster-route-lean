import MixedRawTest
import OddOrbifold

/-! An order-six construction target for order-three recognition.
Only an integral projective line, one projective half-column and two
linear spans enter. Existence of the fields with these properties is open. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Lifts
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def RawData (g h : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
    (M : Type) (_b : AddCommGroup M) (_w : @Module ℂ M _ _b.toAddCommMonoid)
    (D : Gluing.Fields (ZMod (2*n)) A) (C : Gluing.Conformal D),
    Nonempty (LineAndColumn g h n C M) ∧ ZhuTest.RawTest C

variable {g : Aut leechVOA}

def MixedFieldsAt (g : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → RawData g h n

theorem odd_from_fields {n : ℕ} [NeZero n] (ord : orderOf g = n) (odd : Odd n)
    (make : MixedFieldsAt g n) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  obtain ⟨A,_,_,M,_,_,D,C,⟨B⟩,test⟩ := make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  exact B.compare_raw test hy cy quiet odd c oh neg

theorem three_from_fields (ord : orderOf g = 3) (make : MixedFieldsAt g 3) :
    Recognized g := odd_from_fields ord ⟨1,rfl⟩ make

theorem three_at_two_from_fields (ord : orderOf g = 3) (make : MixedFieldsAt g 3)
    (live : realized g) (s : Sample g (orderOf g)) : atTwo s :=
  (at_two_iff live s).mp (three_from_fields ord make)

#print axioms odd_from_fields
#print axioms three_from_fields
#print axioms three_at_two_from_fields
end MonsterRoute.Canonical.Quartic
