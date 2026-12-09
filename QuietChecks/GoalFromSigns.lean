import GoalFromRows
import PrimeCoherence

/-! Use the prior witness for the diagonal sign. Only actions needed
by subdivision require comparison data. No divisor extension or
separate compatibility on an overlap is requested. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Fractional
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def RowsNeeded : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → 1 < n → orderOf g = n →
    (n.Prime ∧ Positive (pack (fixedTheory g)) ∨ AdmissibleTurn X g n ∧ Needed X g n) →
    OrdinaryAt X g n

def ComparisonInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    Needed X g n → AdmissiblyRational (fixedTheory g) →
    ∀ L : Label n → LWModule (fixedTheory g),
      GeneratorTable (U := pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L 0 →
      BeforeExtension (pack (fixedTheory g)) L →
      Nonempty (Comparisons LocalData n (pack (fixedTheory g)) L)

theorem goal_of_comparisons {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (rows : RowsNeeded) (samples : GeneratorSamples)
    (comparisons : ComparisonInputs) (huang : FusionInputs) : Goal G := by
  refine from_coherence (D := LocalData) iso ?_ samples ?_ ?_ ?_ ?_
  · intro X g n _ hx hp ord pos
    obtain ⟨_,L,t,A,_⟩ := ordinary_table hx ord
      (rows X g n hx hp.one_lt ord (Or.inl ⟨hp,pos⟩)) huang
    exact ⟨L,t,A.cover hx hp.one_lt ord⟩
  · intro X g n _ hx adm need
    obtain ⟨rat,L,t,A,support⟩ := ordinary_table hx adm.2.1
      (rows X g n hx adm.1 adm.2.1 (Or.inr ⟨adm,need⟩)) huang
    refine ⟨L,t,A,fun z _ => support z,?_⟩
    intro z ready
    subst t
    exact ⟨rat,comparisons X g n hx adm need rat L A ready⟩
  · intro n _ U L r d e p _ _ _
    exact report_unique r r.given.extra.1 (huang U (Label n)).huang _
  · intro n _ U L _ r quiet w
    obtain ⟨j,h⟩ := w
    obtain ⟨k,eq⟩ := r.ordinary.residue (1,j) _ h
    simp only [one_mul] at eq
    have same := ground_label j k eq
    subst j
    exact single_mirror (report_grid r r.given.extra.1 (huang U (Label n)).huang)
      (r.given.extra.2 quiet h) quiet h
  · apply report_current
    intro p _ _ U L r
    exact ⟨r.given.extra.1,(huang U (Label p)).huang⟩

#print axioms goal_of_comparisons
end MonsterRoute.Canonical.Subdivision
