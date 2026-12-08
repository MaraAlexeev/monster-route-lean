import CoprimeBraiding

/-! The grading operator exists and has finite order on every object,
including an arbitrary extension of simples. No rigidity or abelian
category hypothesis is needed. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y Z W : C}
set_option maxHeartbeats 1600000

def remove (i : Y ⊗ X ≅ 𝟙_ C) (Z : C) : Y ⊗ (X ⊗ Z) ≅ Z :=
  (α_ Y X Z).symm ≪≫ whiskerRightIso i Z ≪≫ λ_ Z

@[reassoc] theorem remove_natural (i : Y ⊗ X ≅ 𝟙_ C) (f : Z ⟶ W) :
    (Y ◁ (X ◁ f)) ≫ (remove i W).hom = (remove i Z).hom ≫ f := by
  change _ ≫ (α_ Y X W).inv ≫ (i.hom ▷ W) ≫ (λ_ W).hom =
    ((α_ Y X Z).inv ≫ (i.hom ▷ Z) ≫ (λ_ Z).hom) ≫ f
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,leftUnitor_naturality]

theorem cancel (i : Y ⊗ X ≅ 𝟙_ C) {f g : Z ⟶ W} (e : X ◁ f = X ◁ g) : f = g := by
  apply (cancel_epi (remove i Z).hom).mp
  rw [← remove_natural,← remove_natural,e]

variable [BraidedCategory C]

def pull (i : Y ⊗ X ≅ 𝟙_ C) (f : X ⊗ Z ⟶ X ⊗ W) : Z ⟶ W :=
  (remove i Z).inv ≫ (Y ◁ f) ≫ (remove i W).hom

theorem pull_spec (i : Y ⊗ X ≅ 𝟙_ C) (f : X ⊗ Z ⟶ X ⊗ W) :
    X ◁ pull i f = f := by
  apply cancel ((β_ X Y) ≪≫ i)
  apply (cancel_mono (remove i W).hom).mp
  rw [remove_natural,pull,Iso.hom_inv_id_assoc]

def op (i : Y ⊗ X ≅ 𝟙_ C) : 𝟭 C ⟶ 𝟭 C where
  app Z := pull i (loop X Z)
  naturality := by
    intro Z W f
    change f ≫ pull i (loop X W) = pull i (loop X Z) ≫ f
    apply cancel i
    rw [whiskerLeft_comp,whiskerLeft_comp,pull_spec,pull_spec]
    unfold loop
    rw [braiding_naturality_right_assoc,braiding_naturality_left,Category.assoc]

def grade (i : Y ⊗ X ≅ 𝟙_ C) (Z : C) : End Z := (op i).app Z

theorem grade_spec (i : Y ⊗ X ≅ 𝟙_ C) (Z : C) :
    loop X Z = X ◁ grade i Z := (pull_spec i _).symm

theorem move (iso : X ≅ Y) {f : Z ⟶ Z} (h : loop X Z = X ◁ f) :
    loop Y Z = Y ◁ f := by
  apply (cancel_epi (iso.hom ▷ Z)).mp
  rw [← whisker_exchange,← h]
  unfold loop
  rw [braiding_naturality_left_assoc,braiding_naturality_right,Category.assoc]

theorem multiply {f g : Z ⟶ Z} (a : loop X Z = X ◁ f) (b : loop Y Z = Y ◁ g) :
    loop (X ⊗ Y) Z = (X ⊗ Y) ◁ (g ≫ f) := by
  unfold loop at b
  have mid : (β_ Y Z).hom ≫ (f ▷ Y) ≫ (β_ Z Y).hom = Y ◁ (g ≫ f) := by
    rw [braiding_naturality_left,← Category.assoc,b,whiskerLeft_comp]
  unfold loop at a ⊢
  rw [braiding_tensor_left_hom,braiding_tensor_right_hom]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ X Z).hom ▷ Y),← comp_whiskerRight,a]
  calc
    _ = (α_ X Y Z).hom ≫
        (X ◁ ((β_ Y Z).hom ≫ (f ▷ Y) ≫ (β_ Z Y).hom)) ≫ (α_ X Y Z).inv := by monoidal
    _ = _ := by rw [mid]; monoidal

theorem powers (i : Y ⊗ X ≅ 𝟙_ C) {P : ℕ → C} (zero : P 0 ≅ 𝟙_ C)
    (step : ∀ k, Nonempty (P k ⊗ X ≅ P (k+1))) (k : ℕ) (Z : C) :
    loop (P k) Z = P k ◁ (grade i Z ^ k : End Z) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply move zero.symm
    change loop (𝟙_ C) Z = (𝟙_ C) ◁ 𝟙 Z
    rw [loop_unit,whiskerLeft_id]
  | succ k ih =>
    rw [pow_succ,End.mul_def]
    exact move (step k).some (multiply ih (grade_spec i Z))

theorem grade_pow (i : Y ⊗ X ≅ 𝟙_ C) (Z : C) {n : ℕ} (p : Period X n) :
    grade i Z ^ n = 1 := by
  obtain ⟨T,⟨zero⟩,step,⟨last⟩⟩ := p
  have e := move last (powers i zero step n Z)
  apply cancel (λ_ (𝟙_ C))
  change (𝟙_ C) ◁ (grade i Z ^ n : End Z) = (𝟙_ C) ◁ 𝟙 Z
  rw [← e,loop_unit,whiskerLeft_id]

#print axioms grade_spec
#print axioms multiply
#print axioms powers
#print axioms grade_pow
end MonsterRoute.OppositeTensor.Grade
