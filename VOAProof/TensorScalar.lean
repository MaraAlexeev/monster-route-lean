import OppositeTensor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Endomorphism

/-! Scalars on invertible objects in a braided category. No field,
simplicity of the unit or semisimplicity is needed. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z : C} (s t : End (𝟙_ C))

def act (s : End (𝟙_ C)) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom

theorem unit : act (1 : End (𝟙_ C)) X = 𝟙 X := by
  change (λ_ X).inv ≫ (𝟙 _ ▷ X) ≫ (λ_ X).hom = _
  simp

theorem times : act (s*t) X = act t X ≫ act s X := by
  change (λ_ X).inv ≫ ((t ≫ s) ▷ X) ≫ (λ_ X).hom = _
  simp [act]

@[reassoc] theorem natural (f : X ⟶ Y) : act s X ≫ f = f ≫ act s Y := by
  unfold act
  change (𝟙_ C ⟶ 𝟙_ C) at s
  simp only [Category.assoc]
  rw [← leftUnitor_naturality,← Category.assoc (s ▷ X),← whisker_exchange,Category.assoc]
  monoidal

theorem at_right (X Y : C) : (act s X) ▷ Y = act s (X ⊗ Y) := by
  unfold act
  change (𝟙_ C ⟶ 𝟙_ C) at s
  monoidal

theorem unit_value : act s (𝟙_ C) = s := by
  unfold act
  change (𝟙_ C ⟶ 𝟙_ C) at s
  rw [unitors_inv_equal,unitors_equal,rightUnitor_naturality, Iso.inv_hom_id_assoc]

theorem cancel_right (i : Y ⊗ Z ≅ 𝟙_ C) {f g : X ⟶ X} (e : f ▷ Y = g ▷ Y) : f = g := by
  have t : f ▷ (Y ⊗ Z) = g ▷ (Y ⊗ Z) := by
    calc
      _ = (α_ X Y Z).inv ≫ ((f ▷ Y) ▷ Z) ≫ (α_ X Y Z).hom := by monoidal
      _ = _ := by rw [e];monoidal
  apply (cancel_epi (X ◁ i.hom ≫ (ρ_ X).hom)).mp
  rw [Category.assoc,Category.assoc,← rightUnitor_naturality,← rightUnitor_naturality,
    ← Category.assoc,← Category.assoc,whisker_exchange,whisker_exchange,t]

theorem faithful (i : X ⊗ Y ≅ 𝟙_ C) (h : act s X = act t X) : s = t := by
  have e : act s (X ⊗ Y) = act t (X ⊗ Y) := by rw [← at_right,← at_right,h]
  have z := natural s i.hom
  rw [e,natural,unit_value,unit_value] at z
  exact ((cancel_epi i.hom).mp z).symm

variable [BraidedCategory C]

theorem at_left (X Y : C) : X ◁ act s Y = act s (X ⊗ Y) := by
  apply (cancel_mono (β_ X Y).hom).mp
  rw [braiding_naturality_right,at_right,natural]

theorem scalar (i : X ⊗ Y ≅ 𝟙_ C) (f : X ⟶ X) : ∃ a : End (𝟙_ C), act a X = f := by
  let a : End (𝟙_ C) := i.inv ≫ (f ▷ Y) ≫ i.hom
  refine ⟨a,cancel_right ((β_ Y X) ≪≫ i) ?_⟩
  rw [at_right]
  apply (cancel_mono i.hom).mp
  rw [natural,unit_value]
  simp [a]

#print axioms scalar
end MonsterRoute.OppositeTensor
