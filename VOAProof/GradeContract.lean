import GradeReduction

/-! Moving the neutral projector through a contraction. The weight
equation can come from a homogeneous left input, or by precomposing
the pairing with the corresponding grade projection on that input.
There is no requirement on the grade of the right input. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalPreadditive CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H K X Y Z W : C}
set_option maxHeartbeats 1800000

def contract (e : X ⊗ Y ⟶ 𝟙_ C) (W : C) : X ⊗ (Y ⊗ W) ⟶ W :=
  (α_ X Y W).inv ≫ (e ▷ W) ≫ (λ_ W).hom

theorem contract_natural (e : X ⊗ Y ⟶ 𝟙_ C) (f : Z ⟶ W) :
    contract e Z ≫ f = (X ◁ (Y ◁ f)) ≫ contract e W := by
  unfold contract
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,leftUnitor_naturality]

theorem insert (e : X ⊗ Y ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ X ⊗ Y) (h : u ≫ e = 𝟙 _) (W : C) :
    ∃ v, v ≫ contract e W = 𝟙 W := by
  refine ⟨(λ_ W).inv ≫ (u ▷ W) ≫ (α_ X Y W).hom, ?_⟩
  unfold contract
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,h,id_whiskerRight,
    Category.id_comp,Iso.inv_hom_id]

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] (i : K ⊗ H ≅ 𝟙_ C)

theorem across (e : X ⊗ Y ⟶ 𝟙_ C) {z : ℂ} (nz : z ≠ 0)
    (wt : (grade i X ▷ Y) ≫ e = z • e) (W : C) :
    (X ◁ grade i (Y ⊗ W)) ≫ contract e W = z⁻¹ • (contract e W ≫ grade i W) := by
  have first : (grade i X ▷ (Y ⊗ W)) ≫ contract e W = z • contract e W := by
    unfold contract
    rw [associator_inv_naturality_left_assoc,← comp_whiskerRight_assoc,wt,
      smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]
  rw [naturality i,tensor i X (Y ⊗ W),← whisker_exchange,Category.assoc,first,Linear.comp_smul,
    inv_smul_smul₀ nz]

theorem contract_project {n : ℕ} [NeZero n] {ζ : ℂ} (root : IsPrimitiveRoot ζ n)
    (j : Fin n) (e : X ⊗ Y ⟶ 𝟙_ C) (wt : (grade i X ▷ Y) ≫ e = ζ^j.val • e) (W : C) :
    (X ◁ part ζ (grade i (Y ⊗ W)) (0 : Fin n)) ≫ contract e W =
      contract e W ≫ part ζ (grade i W) j := by
  have pow (k : ℕ) :
      (X ◁ (grade i (Y ⊗ W) ^ k : End _)) ≫ contract e W =
        ((ζ^j.val)⁻¹ ^ k) • (contract e W ≫ (grade i W ^ k : End _)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,End.mul_def,whiskerLeft_comp,Category.assoc,ih,Linear.comp_smul,
        ← Category.assoc,across i e (pow_ne_zero _ (root.ne_zero (NeZero.ne n))) wt,
        Linear.smul_comp,smul_smul,pow_succ,pow_succ,End.mul_def,Category.assoc]
  unfold part
  rw [whiskerLeft_smul,whiskerLeft_sum,Linear.smul_comp,Linear.comp_smul,
    Preadditive.sum_comp,Preadditive.comp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.val_zero,pow_zero,inv_one,one_pow,one_smul,pow,Linear.comp_smul]

#print axioms contract_project
end MonsterRoute.OppositeTensor.Grade
