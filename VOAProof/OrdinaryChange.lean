import AlgebraPieces

/-! Change the objects at all ends of a trivalent map. In an
associativity diagram both intermediate changes cancel. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
universe v u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B P X Y Z A' B' P' X' Y' Z' : C}
  (a : A' ≅ A) (b : B' ≅ B) (p : P' ≅ P) (x : X' ≅ X) (y : Y' ≅ Y) (z : Z' ≅ Z)

def pull : (A ⊗ B ⟶ P) ≃ (A' ⊗ B' ⟶ P') where
  toFun f := (a.hom ⊗ₘ b.hom) ≫ f ≫ p.inv
  invFun f := (a.inv ⊗ₘ b.inv) ≫ f ≫ p.hom
  left_inv f := by simp [tensorHom_comp_tensorHom_assoc]
  right_inv f := by simp [tensorHom_comp_tensorHom_assoc]

theorem pull_post (f : A ⊗ B ⟶ P) :
    pull a b p f ≫ p.hom = (a.hom ⊗ₘ b.hom) ≫ f := by
  change ((a.hom ⊗ₘ b.hom) ≫ f ≫ p.inv) ≫ p.hom = _
  simp

theorem pull_braid [BraidedCategory C] (f : A ⊗ B ⟶ P) :
    pull b a p ((β_ B A).hom ≫ f) = (β_ B' A').hom ≫ pull a b p f := by
  apply (cancel_mono p.hom).mp
  rw [pull_post,Category.assoc,pull_post,BraidedCategory.braiding_naturality_assoc]

theorem pull_assoc (i : A ⊗ B ⟶ P) (j : P ⊗ X ⟶ Y)
    (k : B ⊗ X ⟶ Z) (l : A ⊗ Z ⟶ Y)
    (h : (i ▷ X) ≫ j = (α_ _ _ _).hom ≫ (A ◁ k) ≫ l) :
    (pull a b p i ▷ X') ≫ pull p x y j =
      (α_ _ _ _).hom ≫ (A' ◁ pull b x z k) ≫ pull a z y l := by
  apply (cancel_mono y.hom).mp
  simp only [Category.assoc,pull_post]
  have left : ((a.hom ⊗ₘ b.hom) ≫ i) ⊗ₘ x.hom =
      ((a.hom ⊗ₘ b.hom) ⊗ₘ x.hom) ≫ i ▷ X := by
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
  have right : a.hom ⊗ₘ ((b.hom ⊗ₘ x.hom) ≫ k) =
      (a.hom ⊗ₘ (b.hom ⊗ₘ x.hom)) ≫ A ◁ k := by
    rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]
  rw [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,pull_post,pull_post,Category.id_comp,Category.id_comp,
    left,right,Category.assoc,h,associator_naturality_assoc,Category.assoc]

#print axioms pull_assoc
end MonsterRoute.OppositeTensor.Ordinary
