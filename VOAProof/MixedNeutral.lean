import MixedZhuOnly
import ReturnCircles
import NeutralRegularity

/-! Recognition needs just the return circles on the original
neutral algebra. The test does not inspect a single product
whose two block indices have nonzero sum. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {D : Gluing.Fields (ZMod (2*n)) A} {C : Gluing.Conformal D}
    (B : LineAndColumn g h n C M) {Y : Obj} {e : ExtendsFixed g Y.V}

namespace LineAndColumn

def ReturnCondition : Prop :=
  ∀ d : ℤ, 0 < d → ∀ u ∈ (fixedTheory (g*h)).grading d, B.j u ∈ ZhuTest.returns C

theorem return_test (test : B.ReturnCondition) : ZhuTest.ReturnsTest C := by
  have pn := NeZero.pos (2*n)
  obtain ⟨s⟩ := Gluing.normalize_cycle pn D.P B.iso
  let I := B.base s (primitive pn)
  intro d p x m e
  obtain ⟨u,rfl⟩ := (B.neutral _).mp e
  apply test d p
  rw [VOA.Deform.grading_eq_L_zero_eigenspace,Module.End.mem_eigenspace_iff]
  apply I.j.inj
  rw [I.j.hom.map_L I.j.conformal,map_smul]
  exact (C.build s).L_zero_grading _ m

theorem regular_from_returns (test : B.ReturnCondition) (hy : Good Y) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (s : D.P.Solution) :
    StronglyRational (C.build s) ∧ Holomorphic (C.build s) := by
  have N := ZhuTest.test_neutral C (B.return_test test) s
  have simple : (C.build s).IsSimple := ZhuTest.simple_of_stress B.vac_live N.stress_in
  have finite := B.raw_finite hy cy quiet odd comm oh neg s simple
  rw [ZhuTest.rawC2_eq C s] at finite
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  refine N.regular ⟨simple,(VertexOperatorAlgebra.selfDual_iff simple).mpr ?_,finite⟩
  intro x hx
  change mode (D.corrected s C.ω) (1+1) x = 0
  rw [D.neutral s _ C.stress_zero]
  exact B.primary hh neg x hx

theorem compare_returns (test : B.ReturnCondition) (hy : Good Y) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) : point Y = moonPoint :=
  B.compare (B.regular_from_returns test hy cy quiet odd comm oh neg) hy cy quiet odd comm oh neg

end LineAndColumn

def ReturnFieldsAt (g : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) →
    ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
      (M : Type) (_b : AddCommGroup M) (_w : @Module ℂ M _ _b.toAddCommMonoid)
      (D : Gluing.Fields (ZMod (2*n)) A) (C : Gluing.Conformal D)
      (B : LineAndColumn g h n C M), B.ReturnCondition

theorem odd_from_returns (ord : orderOf g = n) (odd : Odd n)
    (make : ReturnFieldsAt g n) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  obtain ⟨A,_,_,M,_,_,D,C,B,test⟩ := make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  exact B.compare_returns test hy cy quiet odd c oh neg

theorem three_from_returns (ord : orderOf g = 3) (make : ReturnFieldsAt g 3) :
    Recognized g := odd_from_returns ord ⟨1,rfl⟩ make

#print axioms LineAndColumn.regular_from_returns
#print axioms LineAndColumn.compare_returns
#print axioms odd_from_returns
#print axioms three_from_returns
end MonsterRoute.Canonical.Quartic
