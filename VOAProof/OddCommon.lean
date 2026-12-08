import CoprimeLift
import CommutingInversion

/-! For every odd current-free Leech turn, construct a common cyclic fixed
algebra inside its successor and Moonshine. Its period is twice the turn
order. This constructs the stationary part of a different comparison. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Lifts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {Y : Obj} {g h : Aut leechVOA} {n : ℕ} {e : ExtendsFixed g Y.V}

theorem inversion_move (ord : orderOf h = 2) (inv : ∀ a, image h a = -a) :
    ∃ j : ExtendsFixed h VnatVOA, Cyclic 2 j := by
  have same : action leechTheta = action h :=
    LinearEquiv.ext fun a => (inversion_image a).trans (inv a).symm
  obtain ⟨u,hu⟩ := same_lift (free_of_quiet inversionEmbedding VnatVOA_grading_one) same
  exact move_forward (asMap (X := pack leechVOA) u) u.toLinearEquiv.bijective hu ord inversion_cyclic

theorem odd_common (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic n e) (odd : Odd n) :
    ∃ h : Aut leechVOA, Commute g h ∧ orderOf h = 2 ∧ (∀ a, image h a = -a) ∧
      orderOf (g*h) = 2*n ∧
      (∃ w : Aut Y.V, orderOf w = 2*n ∧ Nonempty (FixedCopy (fixedTheory (g*h)) w)) ∧
      (∃ w : Aut VnatVOA, orderOf w = 2*n ∧ Nonempty (FixedCopy (fixedTheory (g*h)) w)) := by
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨j,cj⟩ := inversion_move oh inv
  have cop := odd.coprime_two_right
  have p : (orderOf g).Coprime (orderOf h) := by rwa [cy.2.1,oh]
  refine ⟨h,c,oh,inv,by rw [c.orderOf_mul_eq_mul_orderOf_of_coprime p,cy.2.1,oh,mul_comm],?_,?_⟩
  · rw [mul_comm 2 n]
    exact common_copy leech_good hy cy c oh (by decide) cop
  · rw [c.eq]
    exact common_copy leech_good moon_good cj c.symm cy.2.1 cy.1 cop.symm

#print axioms odd_common
#check odd_common
end MonsterRoute.Canonical
