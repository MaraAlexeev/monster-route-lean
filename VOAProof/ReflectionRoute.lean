import ReflectedSector
import TwoCircles
import FiniteTraces
import FrameCondition

/-! How the auxiliary construction enters the route. Constructing the
auxiliary algebra and supplying the Leech identifications are separate
mathematical inputs, stated explicitly below. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Reflection Involutions Quartic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}

def Auxiliary {g : Aut V} (s : Sample g (orderOf g)) : Prop :=
  ∃ (A : Type) (_add : AddCommGroup A) (_mod : @Module ℂ A _ _add.toAddCommMonoid)
    (W : VertexOperatorAlgebra A) (r : Roots W) (D : Neutral r (fixedTheory g))
    (J : FixedCopy (fixedTheory g) g) (a : ℂ),
    IsPrimitiveRoot a (orderOf g) ∧
    Nonempty (Sectors D J a (firstModes s.twist) (integral s.twist))

theorem fits_of_auxiliary {g : Aut V} {s : Sample g (orderOf g)}
    (h : Auxiliary s) : fits s V := by
  obtain ⟨_,_,_,_,_,_,_,_,pr,⟨T⟩⟩ := h
  exact place_by_reflection T (pow_orderOf_eq_one g) pr

/-- For each required trace vector supply a model in Leech or the
auxiliary current construction. The auxiliary case produces its own
identification of the two sectors by reflection. -/
def ReferenceCases (K : ℕ) : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬IsConj g moonSign →
    ∀ s : Sample g (orderOf g), ∀ Y : Obj, Good Y →
    (∃ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e) → usesFirst s.twist Y →
    ∃ t : Sample g (orderOf g),
      readings g (K := K) s = readings g t ∧ (fits t leechVOA ∨ Auxiliary t)

theorem moon_of_references {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → VnatVOA.grading d ≤ O₂ VnatVOA)
    (h : ReferenceCases K) : MoonIdentifications := by
  apply (moon_tests_iff cut).mp
  intro g bound off s Y hy e use
  obtain ⟨t,eq,p⟩ := h g bound off s Y hy e use
  exact ⟨t,eq,p.imp id fits_of_auxiliary⟩

/-- One can use any valid cutoff. Its existence is already proved. -/
theorem full_of_references {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (m : ∀ K : ℕ, (∀ d : ℤ, (K:ℤ) ≤ d → VnatVOA.grading d ≤ O₂ VnatVOA) →
      ReferenceCases K) : Goal G := by
  obtain ⟨K,cut⟩ := exists_grading_le_O₂ VnatVOA moon_good.2.1.c2Cofinite
  exact full_of_frames iso l (moon_of_references cut (m K cut))

#print axioms fits_of_auxiliary
#print axioms moon_of_references
#print axioms full_of_references
#check full_of_references
end MonsterRoute.Canonical
