import JoinedPlacement
import PlusOrdinary
import MixedLevel

/-! The odd comparison from ordinary tensor theory of two fixed VOAs.
Only presentations of existing cyclic extensions occur in the hypotheses.
The separation lemma is supplied by BranchDetection in main. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module Seeds OppositeTensor
set_option maxHeartbeats 5700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {g h : Aut leechVOA} {n : ℕ} [NeZero n] {Y : Obj} {e : ExtendsFixed g Y.V}

def OrdinaryAt (g : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) → OrdinaryInput (fixedTheory (g*h)) (2*n)

theorem realize (odd : Odd n) (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    {f : ExtendsFixed h VnatVOA} (mo : Cyclic 2 f)
    (sep : Phases.Axis.Separates (g*h) (2*n))
    (input : OrdinaryAt g n) : TransverseModels g h odd := by
  have adm := mixed_admissible cy quiet odd comm oh neg
  obtain ⟨C,_,_,_,_,_,R,S,K,s,same,co,m⟩ := input h comm oh neg adm
  obtain ⟨A,a,B,mark,base,left⟩ := m _ leech_good _ adm.2.1 (Reflection.original (g*h))
  obtain ⟨F,H,u,v,pair,int⟩ := join_reads K s same m B base mark
    (old_strong mark.1).c2Cofinite adm.2.1 sep odd comm hy cy mo
  exact place_join K s same B base mark co left odd (powers odd comm cy.2.1 oh).1
    (by rw [← cy.2.1,pow_orderOf_eq_one]) adm (mixed_current cy quiet odd mark.1 neg) F H u v pair int

theorem odd_from_ordinary (ord : orderOf g = n) (odd : Odd n)
    (separate : ∀ t : Aut leechVOA, t^(2*n)=1 → Phases.Axis.Separates t (2*n))
    (plus : OrdinaryInput leechVOAPlus 2) (input : OrdinaryAt g n) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  have large := cy.1
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,mo⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  have per : (g*h)^(2*n)=1 := by
    rw [mul_comm,pow_mul,(powers odd c cy.2.1 oh).2,pow_two,sq]
  have plus_test : PlusTest ∨ PlusModels := Or.inr (plus_models plus)
  obtain ⟨V,_,_,_,_,_,R,S,Q,L,l,Z,F,H,a,d,A,_,_,T,v,U,C,D,E,B,⟨j⟩,nz,left,disjoint⟩ :=
    realize odd hy cy quiet c oh neg mo (separate _ per) input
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

#print axioms realize
#print axioms odd_from_ordinary
end MonsterRoute.Canonical.Quartic
