import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Balanced

/-! Opposite products of a cyclic extension in a monoidal category.
If both threefold contractions agree, and tensoring on the left
preserves the evaluation epimorphism, evaluation is already monic.
No duality, trace formula or rigidity theorem is required. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) (d : Y ⊗ X ⟶ 𝟙_ C)

def contracts : Prop :=
  (e ▷ X) ≫ (λ_ X).hom = (α_ X Y X).hom ≫ (X ◁ d) ≫ (ρ_ X).hom

theorem four (x : contracts e d) (y : contracts d e) :
    (e ▷ (X ⊗ Y)) ≫ (λ_ (X ⊗ Y)).hom =
      ((X ⊗ Y) ◁ e) ≫ (ρ_ (X ⊗ Y)).hom := by
  calc
    _ = (α_ (X ⊗ Y) X Y).inv ≫ (((e ▷ X) ≫ (λ_ X).hom) ▷ Y) := by monoidal
    _ = (α_ (X ⊗ Y) X Y).inv ≫
        (((α_ X Y X).hom ≫ (X ◁ d) ≫ (ρ_ X).hom) ▷ Y) := by rw [show _ = _ from x]
    _ = (α_ X Y (X ⊗ Y)).hom ≫ (X ◁ (α_ Y X Y).inv) ≫
        (X ◁ ((d ▷ Y) ≫ (λ_ Y).hom)) := by monoidal
    _ = (α_ X Y (X ⊗ Y)).hom ≫ (X ◁ (α_ Y X Y).inv) ≫
        (X ◁ ((α_ Y X Y).hom ≫ (Y ◁ e) ≫ (ρ_ Y).hom)) := by rw [show _ = _ from y]
    _ = _ := by monoidal

theorem mono (x : contracts e d) (y : contracts d e) (sur : ∀ U, Epi (U ◁ e)) : Mono e := by
  constructor
  intro U f g h
  let _ := sur U
  have eq (a : U ⟶ X ⊗ Y) :
      (U ◁ e) ≫ (ρ_ U).hom ≫ a = ((a ≫ e) ▷ (X ⊗ Y)) ≫ (λ_ (X ⊗ Y)).hom := by
    rw [comp_whiskerRight,Category.assoc,four e d x y]
    rw [← rightUnitor_naturality,← Category.assoc,whisker_exchange,Category.assoc]
  apply (cancel_epi (ρ_ U).hom).mp
  apply (cancel_epi (U ◁ e)).mp
  rw [eq,eq,h]

theorem iso [Balanced C] [Epi e] (x : contracts e d) (y : contracts d e)
    (sur : ∀ U, Epi (U ◁ e)) : IsIso e := by
  let _ := mono e d x y sur
  exact isIso_of_mono_of_epi _

#print axioms iso
end MonsterRoute.OppositeTensor
