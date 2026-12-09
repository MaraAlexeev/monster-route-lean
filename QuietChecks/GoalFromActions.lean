import GoalFromSource
import GoalFromSigns
import SimpleInduction

/-! The ordinary tensor correspondence now supplies both positivity
and a generator sample on admissible turns. In the prime test positivity
is already given. The comparison and group problems remain explicit. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster VOA.Classification.COne
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

theorem Positive.pseudo {U : Obj} (h : Positive U) : PseudoUnitary U.V := by
  intro M _ _ N ir no w live
  obtain ⟨a,r,s⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible N ir
  obtain ⟨k,rfl⟩ := s w live
  by_contra! le
  have small : a.re ≤ 0 := by
    rw [Complex.add_re,Complex.natCast_re] at le
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg k)) le
  obtain ⟨e,b⟩ := h {carrier := M, isMod := N, h := a, realized := r, isLow := s} ir small
  exact no.false ⟨e,b⟩

variable {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]

open SourcePhases

theorem source_actual (hx : Good X) (ord : orderOf g = n) (nice : Nice (fixedTheory g))
    (support : OnlyNext hx ord) : SourceAt X g n :=
  let h := hx.2.1.simple
  ⟨nice,SourcePhases.family h ord,SourcePhases.decomposition h ord,
    SourcePhases.simple h ord,SourcePhases.distinct h ord,SourcePhases.vacuum h ord,
    SourcePhases.generator h ord,support⟩

def RegularInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V), Good X → IsOfFinOrder g → AdmissiblyRational (fixedTheory g)

theorem RegularInputs.strong (reg : RegularInputs) (hx : Good X) (finite : IsOfFinOrder g) :
    StronglyRational (fixedTheory g) :=
  ⟨CyclicFinite.strong_copy (MonsterRoute.Reflection.original g)
    hx.2.1.toStronglyFinite finite.orderOf_pos (pow_orderOf_eq_one g),reg X g hx finite⟩

def ActionInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] (hx : Good X)
    (adm : AdmissibleTurn X g n), StronglyRational (fixedTheory g) → Actions hx adm.2.1

def ProductInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] (hx : Good X), 1 < n →
    ∀ ord : orderOf g = n,
    (n.Prime ∧ Positive (pack (fixedTheory g)) ∨ AdmissibleTurn X g n) →
    Nice (fixedTheory g) → OnlyNext hx ord

theorem goal_of_actions {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) (actions : ActionInputs) (products : ProductInputs)
    (comparisons : ComparisonInputs) (huang : FusionInputs) : Goal G := by
  have strong (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] (hx : Good X)
      (ord : orderOf g = n) : StronglyRational (fixedTheory g) :=
    reg.strong hx (orderOf_pos_iff.mp (by rw [ord]; exact NeZero.pos n))
  refine goal_of_comparisons iso ?_ ?_ comparisons huang
  · intro X g n _ hx big ord branch
    have sr := strong X g n hx ord
    have pos : Nice (fixedTheory g) := by
      rcases branch with h | ⟨adm,_⟩
      · exact ⟨sr,h.2.pseudo⟩
      exact SourcePhases.nice (actions X g n hx adm sr) sr adm.2.2.1
    have ch := products X g n hx big ord (branch.imp_right And.left) pos
    exact (source_actual hx ord pos ch).ordinary
  intro X g n _ hx adm
  have sr := strong X g n hx adm.2.1
  have a := actions X g n hx adm sr
  have pos := SourcePhases.nice a sr adm.2.2.1
  exact generator_sample hx adm.2.1 adm.1 pos (huang (pack (fixedTheory g)))
    (products X g n hx adm.1 adm.2.1 (Or.inr adm) pos) a

#print axioms Positive.pseudo
#print axioms source_actual
#print axioms goal_of_actions
end MonsterRoute.Canonical.Subdivision
