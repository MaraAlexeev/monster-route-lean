import GradeProject
import GradeTensor

/-! Descent of a partial section through induction, and through a
translation to the neutral grade. The first calculation generalizes
LeanVOA McRaeO6Main.section_of_whisker to any target endomorphism. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z W A B : C}
set_option maxHeartbeats 900000

theorem descend (ι : 𝟙_ C ⟶ A) (ε : A ⟶ 𝟙_ C) (split : ι ≫ ε = 𝟙 _)
    (f : Z ⟶ W) (p : W ⟶ W) (s : A ⊗ W ⟶ A ⊗ Z)
    (hs : s ≫ A ◁ f = A ◁ p) : ∃ b, b ≫ f = p := by
  refine ⟨(λ_ W).inv ≫ ι ▷ W ≫ s ≫ ε ▷ Z ≫ (λ_ Z).hom, ?_⟩
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, reassoc_of% hs,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, split, id_whiskerRight,
    Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

theorem translate (i : Y ⊗ X ≅ 𝟙_ C) (f : Z ⟶ W) (p : W ⟶ W)
    (s : X ⊗ W ⟶ X ⊗ Z) (hs : s ≫ X ◁ f = X ◁ p) : ∃ b, b ≫ f = p := by
  refine ⟨pull i s, cancel i ?_⟩
  rw [whiskerLeft_comp,pull_spec,hs]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (i : Y ⊗ X ≅ 𝟙_ C)

theorem shift (p : W ⟶ W) {z : ℂ} (nz : z ≠ 0)
    (hp : p ≫ grade i W = z • p) (hb : grade i B = z⁻¹ • 𝟙 B) :
    (B ◁ p) ≫ grade i (B ⊗ W) = B ◁ p := by
  rw [tensor,hb,smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul,← whiskerLeft_comp,hp,whiskerLeft_smul,inv_smul_smul₀ nz]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem assemble {n : ℕ} [NeZero n] {ζ : ℂ} (root : IsPrimitiveRoot ζ n)
    (t : End W) (f : Z ⟶ W) (sec : ∀ j : Fin n, ∃ b, b ≫ f = part ζ t j) :
    ∃ b, b ≫ f = 𝟙 _ := by
  choose b hb using sec
  exact ⟨∑ j, b j, by rw [Preadditive.sum_comp]; simp_rw [hb]; exact total root t⟩

#print axioms descend
#print axioms translate
#print axioms shift
#print axioms assemble
end MonsterRoute.OppositeTensor.Grade
