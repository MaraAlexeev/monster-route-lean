import LineClifford
import PlusInduction
import TensorRoute

/-! Apply the ordinary fixed-module criterion after reconstruction.
The last comparison may also use ordinary induction over Leech plus. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.Placement
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    {D : Seeds.Cycle U t vac T (2*n)} {C : Seeds.Stress (insert t U) vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}
    (B : Placement g h D C)

include B in
theorem plus_of_regular (regular : StronglyRational (D.algebra C) ∧ Holomorphic (D.algebra C))
    (plus_test : PlusTest ∨ PlusModels)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint := by
  let Z := pack (D.algebra C)
  obtain ⟨_,a,pa,live⟩ := B.prepare hy cy quiet odd comm oh neg
  have hz : Good Z := ⟨D.live,regular⟩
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
  have per := (show (w^n)^2 = 1 by rw [← pow_mul,← ow,pow_orderOf_eq_one])
  rcases plus_test with p|p
  · exact plus_identifies p hy quiet I per
  exact plus_from_models I p hy quiet per

end MonsterRoute.Canonical.Quartic.Placement

namespace MonsterRoute.Canonical.Quartic.Reading
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Module
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {C : Seeds.Stress U vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}
    {D : Seeds.Rows C (2*n)} {E : Seeds.Old C (fixedTheory (g*h))}
    (B : Reading g h D E) (R : Seeds.Adjacent D)
    {M : ZMod (2*n) → LWModule (fixedTheory (g*h))}
    (p : ∀ i, Seeds.Embedding D E i (M i))

include B p in
theorem regular (sf : StronglyFinite R.algebra) (test : Clifford.IntegralOrbit M) :
    StronglyRational R.algebra ∧ Holomorphic R.algebra := by
  let F := B.placement R
  let L := R.cycle.line R.stress F.stress
  have live (i) : ∃ x, L.p i x = x ∧ x ≠ 0 := by
    obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M i).realized
    have inj : Function.Injective (p i).j := Function.LeftInverse.injective (p i).left
    exact ⟨(p i).j x,((p i).right _).symm.trans (congrArg (p i).j ((p i).left x)),
      fun e => nx (inj (e.trans (map_zero _).symm))⟩
  let K := L.graded F.j sf.simple F.neutral live
  have models : K.Models M := by
    refine ⟨fun i => (p i).j,?_,?_⟩
    · intro i
      change LinearMap.range (p i).j = LinearMap.range (D.p i)
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact ⟨_,((p i).right _).symm.trans (congrArg (p i).j ((p i).left x))⟩
      · rintro _ ⟨x,rfl⟩
        exact ⟨_,(p i).right x⟩
    · intro i u k x
      change (p i).j ((M i).isMod.act u k x) = mode (R.algebra.Y (E.j u)) k ((p i).j x)
      rw [B.base.all_old R]
      exact (p i).put u k x
  exact K.regular models sf test

include B R p in
theorem compare_orbit (test : Clifford.IntegralOrbit M) (plus : PlusTest ∨ PlusModels)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint := by
  have sf := ((B.placement R).prepare hy cy quiet odd comm oh neg).1
  exact (B.placement R).plus_of_regular (B.regular R p sf test) plus hy cy quiet odd comm oh neg

#print axioms regular
#print axioms compare_orbit
end MonsterRoute.Canonical.Quartic.Reading
