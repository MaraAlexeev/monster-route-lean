import SeedCompare

/-! No projective field system enters this version of the Leech
comparison. The mixed integral multiplication is constructed
from one adjacent operator. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {g h : Aut leechVOA} {n : ℕ} [NeZero n]

/-- Either give the returned middle sector directly or construct it
using scalar tests with Placement.back_of_passage. -/
def OperatorAt (g : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) →
    ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
      (T : End ℂ A) (vac : A) (U : Set (FormalDist (End ℂ A)))
      (C : Seeds.Stress U vac T) (D : Seeds.Rows C (2*n)) (R : Seeds.Adjacent D)
      (B : Placement g h R.cycle R.stress), B.Test ∧ B.Back

theorem odd_from_operator (ord : orderOf g = n) (odd : Odd n) (make : OperatorAt g n) :
    Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  obtain ⟨A,_,_,T,v,U,C,D,R,B,t,b⟩ := make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  exact B.compare t b hy cy quiet odd c oh neg

theorem three_from_operator (ord : orderOf g = 3) (make : OperatorAt g 3) :
    Recognized g := odd_from_operator ord ⟨1,rfl⟩ make

#print axioms odd_from_operator
#print axioms three_from_operator
end MonsterRoute.Canonical.Quartic
