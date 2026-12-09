import GradeProject
import GradeTensor

/-! The two equations required of a projector by McRae O5.
For a horizontal algebra, use the actual grade projection on any
module object, even if its underlying module is indecomposable. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.MonoidalPreadditive CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {X Y A Z W : C} (i : Y ⊗ X ≅ 𝟙_ C)
    {n : ℕ} [NeZero n] {ζ : ℂ}
set_option maxHeartbeats 1300000

omit [NeZero n] in
theorem projection_tensor (h : loop X A = 𝟙 _) (j : Fin n) :
    part ζ (grade i (A ⊗ Z)) j = A ◁ part ζ (grade i Z) j := by
  have e (k : ℕ) : grade i (A ⊗ Z) ^ k = A ◁ (grade i Z ^ k : End Z) := by
    induction k with
    | zero =>
      rw [pow_zero,pow_zero]
      exact (whiskerLeft_id _ _).symm
    | succ k ih =>
      rw [pow_succ,End.mul_def,pow_succ,End.mul_def,ih,induced i h,whiskerLeft_comp]
  unfold part
  rw [whiskerLeft_smul,whiskerLeft_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [whiskerLeft_smul,e]

omit [NeZero n] in
theorem action (h : loop X A = 𝟙 _) (a : A ⊗ Z ⟶ Z) (j : Fin n) :
    a ≫ part ζ (grade i Z) j = (A ◁ part ζ (grade i Z) j) ≫ a := by
  rw [through a (naturality i a),projection_tensor i h]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
@[reassoc] private theorem loop_left (f : X ⟶ Y) :
    (f ▷ Z) ≫ loop Y Z = loop X Z ≫ (f ▷ Z) := by
  unfold loop
  rw [braiding_naturality_left_assoc,braiding_naturality_right,Category.assoc]

omit [NeZero n] in
theorem cancel_phase {P : ℕ → C} (zero : P 0 ≅ 𝟙_ C)
    (step : ∀ k, Nonempty (P k ⊗ X ≅ P (k+1)))
    {z : ℂ} (nz0 : z ≠ 0) (p : Z ⟶ Z) (hp : p ≫ grade i Z = z • p)
    (put : ∀ k : Fin n, P k.val ⟶ A) (get : ∀ k : Fin n, A ⟶ P k.val)
    (split : ∑ k, get k ≫ put k = 𝟙 A)
    (g : A ⟶ A) (phase : ∀ k, put k ≫ g = ((z)^k.val)⁻¹ • put k) :
    (A ◁ p) ≫ loop A Z ≫ (g ▷ Z) =
      A ◁ p := by
  have power (k : ℕ) : p ≫ (grade i Z ^ k : End Z) = (z)^k • p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,End.mul_def,← Category.assoc,
        hp,
        Linear.smul_comp,ih,smul_smul,pow_succ']
  have each (k : Fin n) : (put k ▷ Z) ≫ (A ◁ p) ≫ loop A Z ≫ (g ▷ Z) =
      (put k ▷ Z) ≫ (A ◁ p) := by
    have nz := pow_ne_zero k.val nz0
    rw [← whisker_exchange_assoc,← whisker_exchange,loop_left_assoc,
      powers i zero step,← comp_whiskerRight,phase,
      ← Category.assoc,← whiskerLeft_comp,power,whiskerLeft_smul,
      smul_whiskerRight,Linear.smul_comp,Linear.comp_smul,smul_smul,
      mul_inv_cancel₀ nz,one_smul]
  have d : ∑ k, (get k ▷ Z) ≫ (put k ▷ Z) = 𝟙 _ := by
    simp_rw [← comp_whiskerRight]
    rw [← sum_whiskerRight,split,id_whiskerRight]
  change (A ◁ p) ≫ loop A Z ≫ (g ▷ Z) = A ◁ p
  calc
    _ = (∑ k, (get k ▷ Z) ≫ (put k ▷ Z)) ≫ (A ◁ p) ≫ loop A Z ≫ (g ▷ Z) := by
      rw [d,Category.id_comp]
    _ = (∑ k, (get k ▷ Z) ≫ (put k ▷ Z)) ≫ (A ◁ p) := by
      simp only [Preadditive.sum_comp,Category.assoc,each]
    _ = _ := by rw [d,Category.id_comp]

#print axioms action
#print axioms cancel_phase
end MonsterRoute.OppositeTensor.Grade
