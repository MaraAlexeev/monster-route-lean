import SimpleLoops
import TensorChannels
import TensorInduce

/-! Move an induced action onto arbitrary representatives. Schur
is applied to each simple translate before computing the character. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type} [AddCommGroup G] (A : Phases C G) {X : C} {Y : G → C}
    (e : ∀ i, A.obj i ⊗ X ≅ Y i)
set_option maxHeartbeats 1800000

def shiftMap (i j k : G) (p : i+j=k) : A.obj i ⊗ Y j ⟶ Y k :=
  (A.obj i ◁ (e j).inv) ≫ A.induced X i j k p ≫ (e k).hom

theorem shift_unit (i : G) :
    (A.one.hom ▷ Y i) ≫ A.shiftMap e 0 i i (zero_add _) = (λ_ _).hom := by
  rw [shiftMap,← whisker_exchange_assoc,← Category.assoc (A.one.hom ▷ _),A.induced_unit]
  simp

theorem shift_assoc (i j k d b f : G) (p : i+j=d) (q : j+k=b) (r : d+k=f) (t : i+b=f) :
    (A.mul i j d p ▷ Y k) ≫ A.shiftMap e d k f r =
      (α_ _ _ _).hom ≫ (A.obj i ◁ A.shiftMap e j k b q) ≫ A.shiftMap e i b f t := by
  simp only [shiftMap,whiskerLeft_comp,Category.assoc]
  rw [← whiskerLeft_comp_assoc _ (e b).hom (e b).inv,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp,
    ← whisker_exchange_assoc,← Category.assoc (A.mul i j d p ▷ _),A.induced_assoc X i j k d b f p q r t]
  monoidal

theorem shift_iso [Balanced C] (a : A.Onto) (i j k : G) (p : i+j=k) :
    IsIso (A.shiftMap e i j k p) := by
  let _ := A.induced_iso X a i j k p
  unfold shiftMap
  infer_instance

include e in
theorem shift_character [Abelian C] (a : A.Onto) (S : SimpleScalars C) (x : Simple X) :
    ∃ χ : G → ℂ, χ 0 = 1 ∧ (∀ i j, χ (i+j) = χ i * χ j) ∧
      ∀ i j, S.Pair (A.obj i) (Y j) (χ i) := by
  choose χ h using fun i => S.exists_pair (A.invertible a i) x
  refine ⟨χ,?_,?_,?_⟩
  · apply (h 0).unique _ (A.invertible a 0) x
    exact ((S.pair_one).mpr loop_unit).map A.one
  · intro i j
    let _ := A.strong a i j (i+j) rfl
    exact (h _).unique (((h i).mul (h j)).map (asIso (A.mul i j (i+j) rfl)))
      (A.invertible a _) x
  · intro i j
    obtain ⟨s,v,q⟩ := h i
    have p : S.Pair (A.obj i) (A.obj j ⊗ X) (χ i) := ⟨s,v,A.loop_induced X a i j q⟩
    exact (p.symm.map (e j)).symm

#print axioms shift_assoc
#print axioms shift_character
end MonsterRoute.OppositeTensor.Phases
