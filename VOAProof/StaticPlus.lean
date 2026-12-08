import StaticCompare
import PlusRoute

/-! A second static test can replace the entire reverse passage.
This version needs only the reconstructed half-period fixed copy. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.Placement
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A F : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    {D : Seeds.Cycle U t vac T (2*n)} {C : Seeds.Stress (insert t U) vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}
    (B : Placement g h D C) {R : Static.Data A F} {j : F → A}

theorem plus (test : B.Test) (plus_test : PlusTest)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint := by
  let Z := pack (D.algebra C)
  obtain ⟨sf,a,pa,live⟩ := B.prepare hy cy quiet odd comm oh neg
  have hz : Good Z := ⟨D.live,(B.neutral_test test).regular sf⟩
  have pn := lt_trans zero_lt_one cy.1
  have pz := (D.line C B.stress).period (root n)
  obtain ⟨w,ow,⟨S⟩⟩ := source_tower leech_good hy cy comm oh (by decide) odd.coprime_two_right rfl
  obtain ⟨P⟩ := sparse_map (Z := Z) leech_good cy B.copy S B.original B.even B.action live
  have c : Products.Cycle B.z w (2*n) :=
    ⟨by omega,pz,by rw [mul_comm,← ow,pow_orderOf_eq_one],hz.2.1.simple,hy.2.1.simple⟩
  obtain ⟨b,_,strip⟩ := P.strip B.copy S.base hz.2.1 hy.2.1 c (pa.ne_zero pn.ne')
    (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow])
  have u : Anchor B.z w (B.copy.pairs S.base) :=
    B.copy.graph_pairs S.base pz c.pos ▸ (B.copy.neutral S.base pz c.pos).anchor
  obtain ⟨J,_⟩ := strip.fixed_copy u c pn pa
  have sq : B.z^n * B.z^n = 1 := by rw [← pow_add,← two_mul];exact pz
  have charge := (B.j.charge hz.1).trans (((forgetFixed (g*h)).charge leech_good.1).symm.trans leechVOA_centralCharge)
  have iso := leech_of_negation hz charge B.loud (B.z^n) (fun _ hx => order_two_negates J.j quiet sq hx)
  obtain ⟨I⟩ := plus_fixed_copy iso quiet (half_period (Z := Z) pn B.exact_order) J
  exact plus_identifies plus_test hy quiet I (by rw [← pow_mul,← ow,pow_orderOf_eq_one])

theorem compare_either (H : R.Realized B.z j) (test : R.Test) (last : B.Back ∨ PlusTest)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint := by
  rcases last with back|p
  · exact B.compare_static H test back hy cy quiet odd comm oh neg
  exact B.plus (B.static_test H (B.prepare hy cy quiet odd comm oh neg).1.selfDual test) p
    hy cy quiet odd comm oh neg

#print axioms compare_either
end MonsterRoute.Canonical.Quartic.Placement
