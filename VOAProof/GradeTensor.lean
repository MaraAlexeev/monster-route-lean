import NaturalGrade

/-! Grades add on products and on every summand or quotient. The
operator on an induced module is unchanged on horizontal translates. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {X Y Z W : C} (i : Y ⊗ X ≅ 𝟙_ C)
set_option maxHeartbeats 1600000

@[reassoc] theorem naturality (f : Z ⟶ W) :
    f ≫ grade i W = grade i Z ≫ f := (op i).naturality f

theorem tensor (Z W : C) :
    grade i (Z ⊗ W) = (grade i Z ▷ W) ≫ (Z ◁ grade i W) := by
  apply cancel i
  rw [← grade_spec]
  unfold loop
  rw [braiding_tensor_right_hom,braiding_tensor_left_hom]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc (Z ◁ _),← whiskerLeft_comp,
    show (β_ X W).hom ≫ (β_ W X).hom = _ from grade_spec i W,
    associator_inv_naturality_right_assoc,Iso.hom_inv_id_assoc,whisker_exchange_assoc,
    ← Category.assoc ((β_ X Z).hom ▷ W),← comp_whiskerRight,
    show (β_ X Z).hom ≫ (β_ Z X).hom = _ from grade_spec i Z,
    associator_naturality_right,associator_naturality_middle_assoc,
    Iso.inv_hom_id_assoc,whiskerLeft_comp]

theorem neutral {Z : C} (h : loop X Z = 𝟙 _) : grade i Z = 𝟙 Z := by
  apply cancel i
  rw [← grade_spec,h,whiskerLeft_id]

theorem induced (h : loop X Z = 𝟙 _) (W : C) :
    grade i (Z ⊗ W) = Z ◁ grade i W := by
  rw [tensor,neutral i h,id_whiskerRight,Category.id_comp]

#print axioms tensor
#print axioms induced
end MonsterRoute.OppositeTensor.Grade
