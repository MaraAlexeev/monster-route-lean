import PrimeOrdinary
import PrimeCurrentInput

/-! Final variant for independently realized divisor extensions. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Products Fractional
open scoped Classical
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Inputs from one application of the split cyclic theorem.
There are no inclusions or product comparisons between boxes. -/
def Boxes (D : Data) : Prop :=
  ∀ (X : Obj) (t : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X t n →
    ∃ (L : Label n → LWModule (fixedTheory t))
      (src : Copy (pack (fixedTheory t)) X L (H n n)),
      (∀ m : ℕ, ∀ x, (t^m) x = x ↔ ∀ i, (m:ZMod n)*i.val.2 ≠ 0 → src.gr.p i x = 0) ∧
      (∀ d, d ∣ n → Nonempty (Stage (pack (fixedTheory t)) L d)) ∧
      (∀ s : Sample t n, ∃ j, (L (1,j)).isMod.weight s.w ≠ ⊥) ∧
      (∀ i : ℕ, 0 < i → i < n → Nonempty (LiftRow X t n i (L (i,0)))) ∧
      D n (pack (fixedTheory t)) L

/-- On the common ordinary data, read classification, residue and
positivity, then apply extension uniqueness on each intersection. -/
def Classification (D : Data) : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V),
    D n U L → Ordinary U L ∧
      ∀ d e p, d ∣ n → e*p = d → p.Prime → UniqueOver U L (H n d ⊓ H n e)

theorem split_of_boxes {D : Data} (boxes : Boxes D) (cl : Classification D) :
    SplitTheory (WithClasses D) := by
  intro X t n _ hx adm
  obtain ⟨L,A,pow,s,w,r,h⟩ := boxes X t n hx adm
  obtain ⟨o,u⟩ := cl n _ _ h
  exact ⟨L,independent hx (o.base_positive A) o.dis A pow s u,w,r,h,o.complete⟩

theorem boxes_goal {D : Data} {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (spec : PrimeSpectrum) (boxes : Boxes D) (cl : Classification D)
    (mirror : Reflection D) (current : Current D) (finite : FixedCofinite) : Goal G :=
  current_goal iso spec (split_of_boxes boxes cl) mirror current finite

#print axioms split_of_boxes
#print axioms boxes_goal
end MonsterRoute.Canonical.Subdivision
