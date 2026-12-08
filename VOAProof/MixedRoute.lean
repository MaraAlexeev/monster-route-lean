import OddCommon
import MixedEnergy
import MixedReflection
import GridRoute

/-! Odd prime Leech comparison through the common fixed algebra of the
turn times inversion. The stationary copies and energy test are proved
here. The mixed twist and the charged extension with its separate summands
are still inputs. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Lifts Fractional Reflection
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {Y : Obj} {g h : Aut leechVOA} {n : ℕ} {e : ExtendsFixed g Y.V}
  {z : Aut Y.V} {w : Aut VnatVOA}

/-- The two copies use the restrictions of the actual maps on the two edges. -/
theorem mixed_ready (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic n e)
    (prime : n.Prime) (odd : Odd n) :
    ∃ (h : Aut leechVOA) (j : ExtendsFixed h VnatVOA), Commute g h ∧ orderOf h = 2 ∧
      (∀ a, image h a = -a) ∧ Cyclic 2 j ∧ orderOf (g*h) = 2*n ∧
      (∃ z : Aut Y.V, orderOf z = 2*n ∧
        ∃ I : FixedCopy (fixedTheory (g*h)) z, overBase (X := pack leechVOA) e I) ∧
      (∃ w : Aut VnatVOA, orderOf w = 2*n ∧
        ∃ J : FixedCopy (fixedTheory (g*h)) w, overBase (X := pack leechVOA) (Y := pack VnatVOA) j J) ∧
      ∀ s : Sample (g*h) (2*n), s.w = 1 - 1/((2*n:ℕ):ℂ) := by
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨j,cj⟩ := inversion_move oh inv
  have cop := odd.coprime_two_right
  have p : (orderOf g).Coprime (orderOf h) := by rwa [cy.2.1,oh]
  have ord : orderOf (g*h) = 2*n := by
    rw [c.orderOf_mul_eq_mul_orderOf_of_coprime p,cy.2.1,oh,mul_comm]
  refine ⟨h,j,c,oh,inv,cj,ord,?_,?_,?_⟩
  · rw [mul_comm 2 n]
    exact common_copy_over leech_good hy cy c oh (by decide) cop
  · rw [c.eq]
    exact common_copy_over leech_good moon_good cj c.symm cy.2.1 cy.1 cop.symm
  · have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
    exact prime_mixed_weight quiet cy prime odd (by rw [← ord,pow_orderOf_eq_one])
      (fun _ hx => order_two_negates j VnatVOA_grading_one sq hx)

/-- Remaining construction. No map between the two moving phases is supplied.
The last equation only places the mixed ground vector at its original energy. -/
def MixedInput {t : Aut leechVOA} (I : FixedCopy (fixedTheory t) z)
    (J : FixedCopy (fixedTheory t) w) (N : ℕ) : Prop :=
  ∃ (s : Sample t N) (A : Type) (_add : AddCommGroup A)
    (_mod : @Module ℂ A _ _add.toAddCommMonoid) (T : VertexOperatorAlgebra A)
    (H K : T.grading 1) (D : Core H K (fixedTheory t)), Axes H K ∧
    Nonempty (MixedCopies D I J N) ∧
    (∃ b : ℂ, D.put (fixedTheory t).conformalVector = T.conformalVector -
      (1/(4*(N:ℂ))) • T.smul H (-1) H - b • T.smul K (-1) K) ∧
    ∃ x : A, x ≠ 0 ∧ HighestAt H K 2 0 x ∧
      T.smul (D.put (fixedTheory t).conformalVector) 1 x = s.w • x

theorem mixed_identifies {t : Aut leechVOA} {I : FixedCopy (fixedTheory t) z}
    {J : FixedCopy (fixedTheory t) w} (hy : Good Y) (hn : 1 < n)
    (oz : orderOf z = n) (ow : orderOf w = n)
    (weight : ∀ s : Sample t n, s.w = 1 - 1/(n:ℂ)) (input : MixedInput I J n) :
    point Y = moonPoint := by
  obtain ⟨s,A,ad,mo,T,H,K,D,axes,⟨M⟩,⟨b,stress⟩,x,ne,peak,low⟩ := input
  rw [weight s] at low
  obtain ⟨r,_,nr,hr,kr⟩ := D.fricke_current (by omega) stress ne peak low
  have q : (fixedTheory t).grading 1 = ⊥ := by
    apply bot_unique
    intro u hu
    have m := J.j.grade 1 hu
    rw [VnatVOA_grading_one,Submodule.mem_bot,← map_zero J.j.f] at m
    exact J.j.inj m
  exact same.mpr (M.identify hy.2.1 moon_good.2.1 hn
    (by rw [← oz,pow_orderOf_eq_one]) (by rw [← ow,pow_orderOf_eq_one]) q axes r nr hr kr)

/-- For a single realized odd prime turn, supply the mixed extension for
the anchored copies. Every weight-two test for that turn then follows. -/
theorem mixed_at_two (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic (orderOf g) e)
    (prime : (orderOf g).Prime) (odd : Odd (orderOf g))
    (build : ∀ (h : Aut leechVOA) (j : ExtendsFixed h VnatVOA), Commute g h →
      orderOf h = 2 → (∀ a, image h a = -a) → Cyclic 2 j → orderOf (g*h) = 2*orderOf g →
      ∀ (z : Aut Y.V) (w : Aut VnatVOA), orderOf z = 2*orderOf g → orderOf w = 2*orderOf g →
      ∀ (I : FixedCopy (fixedTheory (g*h)) z) (J : FixedCopy (fixedTheory (g*h)) w),
        overBase (X := pack leechVOA) e I → overBase (X := pack leechVOA) (Y := pack VnatVOA) j J → MixedInput I J (2*orderOf g))
    (s : Sample g (orderOf g)) : atTwo s := by
  obtain ⟨h,j,c,oh,inv,cj,ord,⟨z,oz,I,hi⟩,⟨w,ow,J,hj⟩,wt⟩ :=
    mixed_ready hy quiet cy prime odd
  have m := mixed_identifies hy (by have := prime.one_lt; omega) oz ow wt
    (build h j c oh inv cj ord z w oz ow I J hi hj)
  apply (at_two_iff ⟨Y,hy,quiet,e,cy⟩ s).mp
  intro Z hz _ f cz
  exact (one_turn leech_good hz hy cz cy).trans m

/-- Only one pair of placements is needed. This version also applies at
odd composite orders when the original energy has excess 1/n. -/
theorem mixed_at_two_of_one (hy : Good Y) (quiet : Y.quiet) (cy : Cyclic (orderOf g) e)
    (odd : Odd (orderOf g)) (s : Sample g (orderOf g))
    (energy : s.w = 1 + 1/(orderOf g:ℂ))
    (oh : orderOf h = 2) (inv : ∀ a, image h a = -a) (ot : orderOf (g*h) = 2*orderOf g)
    (oz : orderOf z = 2*orderOf g) (ow : orderOf w = 2*orderOf g)
    {I : FixedCopy (fixedTheory (g*h)) z} {J : FixedCopy (fixedTheory (g*h)) w}
    (input : MixedInput I J (2*orderOf g)) : atTwo s := by
  obtain ⟨j,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have pn : 0 < orderOf g := lt_trans zero_lt_one cy.1
  have nz : (orderOf g:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy quiet
  have en := energy_formula s.twist F pn (pow_orderOf_eq_one g) leech_good.2.1
    leech_good.2.2 leechVOA_centralCharge r ph s.low (fun q => s.ne (q.le s.mem))
  have bal : 4*(orderOf g:ℂ)*a = ∑ i, (r i:ℂ)*(orderOf g-r i) := by
    unfold Balance at b
    exact_mod_cast b
  have val : (a:ℂ)/orderOf g = 1 + 1/(orderOf g:ℂ) := by
    rw [← energy,en,← bal]
    field_simp
  have wt (t : Sample (g*h) (2*orderOf g)) : t.w = 1 - 1/((2*orderOf g:ℕ):ℂ) := by
    rw [mixed_weight pn odd (by rw [← ot,pow_orderOf_eq_one])
      (fun _ hx => order_two_negates j VnatVOA_grading_one sq hx) F r ph b t,val]
    push_cast
    field_simp
    ring
  have m := mixed_identifies hy (by omega) oz ow wt input
  apply (at_two_iff ⟨Y,hy,quiet,e,cy⟩ s).mp
  intro Z hz _ f cz
  exact (one_turn leech_good hz hy cz cy).trans m

#print axioms mixed_at_two_of_one
#print axioms mixed_ready
#print axioms mixed_identifies
#print axioms mixed_at_two
#check mixed_at_two
end MonsterRoute.Canonical.Quartic
