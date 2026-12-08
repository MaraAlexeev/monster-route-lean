import SparseCofinite
import RawOdd
import LineIndependence

/-! C₂ cofiniteness of the mixed line follows from the given quiet
edge. Only the Zhu span remains to be checked on the raw line. -/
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
include B

theorem vac_live : C.vac ≠ 0 := by
  intro z
  have e : (fixedTheory (g*h)).vacuum = 0 := B.inj (B.unit.trans (z.trans (map_zero B.j).symm))
  exact leech_good.1 (congrArg Subtype.val e)

theorem raw_finite (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (s : D.P.Solution) (simple : (C.build s).IsSimple) :
    FiniteDimensional ℂ (A ⧸ ZhuTest.rawC2 D) := by
  have hn := cy.1
  have pn : 0 < 2*n := by omega
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hg : (g*h)^(n+1) = g := by
    rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  have per : (g*h)^(2*n) = 1 := by rw [mul_comm,pow_mul,hh,ph]
  have sd : (C.build s).SelfDual := (VertexOperatorAlgebra.selfDual_iff simple).mpr (by
    intro x hx
    change mode (D.corrected s C.ω) (1+1) x = 0
    rw [D.neutral s _ C.stress_zero]
    exact B.primary hh neg x hx)
  let L := normalizedLine C s
  have pr := primitive pn
  have pa := (odd_labels (X := pack leechVOA) hn odd hg hh _ pr).2.1
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mixed_current cy quiet odd per neg B.generator)
  let y := B.currents ⟨x,hx⟩
  have ny : y ≠ 0 := fun z => nx (congrArg Subtype.val (B.faithful (z.trans (map_zero B.currents).symm)))
  have loud : ¬ (pack (C.build s)).quiet := fun q => ny (q.le (B.current_grade _))
  have ord := L.exact_order pr (by omega) ⟨y,B.primitive_block _,ny⟩
  rw [ZhuTest.rawC2_eq C s]
  refine sparse_cofinite (Z := pack (C.build s)) hy B.vac_live simple sd cy quiet odd comm oh
    (B.base s pr) ord loud pa B.original B.even ?_ ?_
  · intro u i t
    change B.even ((C.build s).smul (B.j u) i t) = _
    rw [B.acts,B.even_action]
    rfl
  · obtain ⟨u,hu,nu⟩ := B.even_live
    have t := L.eigen pr (show L.toBlocks.In ((n+1:ℕ) : ZMod (2*n)) u from hu)
    rw [ZMod.val_natCast_of_lt (by omega : n+1 < 2*n)] at t
    exact ⟨u,t,nu⟩

theorem compare_zhu (van : ∀ d : ℤ, 0 < d → C.grading d ≤ ZhuTest.rawO C)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) : point Y = moonPoint := by
  obtain ⟨s⟩ := Gluing.normalize_cycle (NeZero.pos (2*n)) D.P B.iso
  have simple : (C.build s).IsSimple := ZhuTest.simple_of_vanish B.vac_live
    (fun d p => (van d p).trans (ZhuTest.rawO_le C s))
  have finite := B.raw_finite hy cy quiet odd comm oh neg s simple
  exact B.compare_raw ⟨finite,van⟩ hy cy quiet odd comm oh neg

theorem finite_window (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (s : D.P.Solution) (simple : (C.build s).IsSimple) :
    ∃ b : ℕ, (∀ d : ℤ, b ≤ d → C.grading d ≤ ZhuTest.rawC2 D) ∧
      ((∀ d : ℤ, 0 < d → d < b → C.grading d ≤ ZhuTest.rawO C) → point Y = moonPoint) := by
  obtain ⟨b,cut,test⟩ := ZhuTest.raw_window C s (B.raw_finite hy cy quiet odd comm oh neg s simple)
  exact ⟨b,cut,fun t => B.compare_raw (test.mpr t) hy cy quiet odd comm oh neg⟩
end LineAndColumn

def ZhuFieldsAt (g : Aut leechVOA) (n : ℕ) [NeZero n] : Prop :=
  ∀ h, Commute g h → orderOf h = 2 → (∀ x ∈ leechVOA.grading 1, h x = -x) →
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) →
    ∃ (A : Type) (_a : AddCommGroup A) (_v : @Module ℂ A _ _a.toAddCommMonoid)
      (M : Type) (_b : AddCommGroup M) (_w : @Module ℂ M _ _b.toAddCommMonoid)
      (D : Gluing.Fields (ZMod (2*n)) A) (C : Gluing.Conformal D),
      Nonempty (LineAndColumn g h n C M) ∧ ∀ d : ℤ, 0 < d → C.grading d ≤ ZhuTest.rawO C

theorem odd_from_zhu (ord : orderOf g = n) (odd : Odd n)
    (make : ZhuFieldsAt g n) : Recognized g := by
  intro Y hy quiet e cy
  rw [ord] at cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have neg : ∀ x ∈ leechVOA.grading 1, h x = -x :=
    fun _ hx => order_two_negates i VnatVOA_grading_one sq hx
  obtain ⟨A,_,_,M,_,_,D,C,⟨B⟩,test⟩ := make h c oh neg (mixed_admissible cy quiet odd c oh neg)
  exact B.compare_zhu test hy cy quiet odd c oh neg

theorem three_from_zhu (ord : orderOf g = 3) (make : ZhuFieldsAt g 3) :
    Recognized g := odd_from_zhu ord ⟨1,rfl⟩ make

#print axioms LineAndColumn.raw_finite
#print axioms LineAndColumn.compare_zhu
#print axioms LineAndColumn.finite_window
#print axioms odd_from_zhu
#print axioms three_from_zhu
end MonsterRoute.Canonical.Quartic
