import SeedOrbit
import Exhaustion
import PullAxis

/-! An ordinary tensor route with no mixed regularity test. The original
Leech axis supplies exhaustion by holomorphicity. Transversality forces
the ordinary integral orbit condition for the joined axis. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module Seeds
open OppositeTensor
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false


def indices (n : ℕ) : ZMod (2*n) →+ ZMod n × ZMod 2 where
  toFun := labels n
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

variable {g h : Aut leechVOA} {n : ℕ} [NeZero n]

def TransverseModels (g h : Aut leechVOA) (odd : Odd n) : Prop :=
  ∃ (V : Type 1) (_c : Category.{0} V) (_m : MonoidalCategory V)
    (_b : BraidedCategory V) (_e : Balanced V) (_ab : Abelian V)
    (R : Realization (fixedTheory (g*h)) V)
    (S : SimpleScalars V) (K : OrdinaryComparison R S)
    (L : Phases V (ZMod (2*n))) (l : L.Onto) (Z : Phases.Axis L l R leechVOA)
    (F : Phases V (ZMod n)) (H : Phases V (ZMod 2)) (a : F.Onto) (b : H.Onto)
    (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
    (T : Module.End ℂ A) (vac : A) (U : Set (FormalDist (End ℂ A)))
    (C : Stress U vac T) (D : Rows C (2*n)) (E : Old C (fixedTheory (g*h)))
    (_B : Reading g h D E),
    let P := axes odd F H a b
    let o := onto_axes odd F H a b
    Nonempty (∀ i, Seeds.Embedding D E i (P.row o R (labels n i))) ∧
    (P.row o R (labels n 1)).isMod.weight 1 ≠ ⊥ ∧
    K.UnitLaw Z ∧ L.Transverse (P.pull (indices n))

def TransverseAt (g : Aut leechVOA) (odd : Odd n) : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → TransverseModels g h odd

theorem odd_from_transverse (ord : orderOf g = n) (odd : Odd n) (large : 1 < n)
    (plus_test : PlusTest ∨ PlusModels) (make : TransverseAt g odd) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  have half : (g*h)^n = h := by
    rw [c.mul_pow,← ord,pow_orderOf_eq_one,one_mul,ord]
    obtain ⟨j,q⟩ := odd
    rw [q,pow_succ,pow_mul,pow_two,sq,one_pow,one_mul]
  have per : (g*h)^(2*n) = 1 := by
    rw [mul_comm,pow_mul,half,pow_two,sq]
  obtain ⟨V,_,_,_,_,_,R,S,Q,L,l,Z,F,H,a,d,A,_,_,T,v,U,C,D,E,B,⟨j⟩,nz,left,disjoint⟩ :=
    make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  have two : (1+1 : ZMod (2*n)) ≠ 0 := by
    intro q
    have t : ((2:ℕ):ZMod (2*n)) = 0 := by simpa [one_add_one_eq_two] using q
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp t)
    omega
  let K := (axes odd F H a d).adjacent (onto_axes odd F H a d) R (labels n) (step_label n) j
    (old_strong per).c2Cofinite two B.base.supplied x hx nx
  have orbit := Q.integral_orbit ((axes odd F H a d).pull_onto (indices n) (onto_axes odd F H a d))
    Z left (old_strong per).c2Cofinite leech_good.2.1 leech_good.2.2 disjoint
  exact B.compare_orbit K j orbit plus_test hy cy quiet odd c oh neg

theorem three_from_transverse (ord : orderOf g = 3) (plus_test : PlusTest ∨ PlusModels)
    (make : TransverseAt g (show Odd 3 from ⟨1,rfl⟩)) : Recognized g :=
  odd_from_transverse ord ⟨1,rfl⟩ (by decide) plus_test make

#print axioms odd_from_transverse
#print axioms three_from_transverse
end MonsterRoute.Canonical.Quartic
