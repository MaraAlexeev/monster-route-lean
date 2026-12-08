import PhaseJoin

/-! The mixed multiplication restricts on both axes to the original
products, via the canonical unit isomorphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
universe v u w w'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G] {H : Type w'} [AddCommGroup H]
    (A : Phases C G) (B : Phases C H)

theorem units : (A.one.hom ⊗ₘ A.one.hom) ≫ A.mul 0 0 0 (zero_add _) =
    (λ_ (𝟙_ C)).hom ≫ A.one.hom := by
  rw [tensorHom_def',Category.assoc,A.left,leftUnitor_naturality]

variable (h : Central A B)
def first (i : G) : A.obj i ≅ (join A B h).obj (i,0) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ B.one
def second (j : H) : B.obj j ≅ (join A B h).obj (0,j) :=
  (λ_ _).symm ≪≫ whiskerRightIso A.one _

theorem first_unit : A.one.hom ≫ (first A B h 0).hom = (join A B h).one.hom := by
  change A.one.hom ≫ (ρ_ _).inv ≫ (_ ◁ B.one.hom) = (λ_ _).inv ≫ (A.one.hom ⊗ₘ B.one.hom)
  rw [← Category.assoc,rightUnitor_inv_naturality,unitors_inv_equal (C:=C),tensorHom_def,
    Category.assoc]

theorem second_unit : B.one.hom ≫ (second A B h 0).hom = (join A B h).one.hom := by
  change B.one.hom ≫ (λ_ _).inv ≫ (A.one.hom ▷ _) = (λ_ _).inv ≫ (A.one.hom ⊗ₘ B.one.hom)
  rw [← Category.assoc,leftUnitor_inv_naturality,tensorHom_def',Category.assoc]

theorem first_mul (i j k : G) (p : i+j=k) :
    ((first A B h i).hom ⊗ₘ (first A B h j).hom) ≫
      (join A B h).mul (i,0) (j,0) (k,0) (Prod.ext p (zero_add _)) =
        A.mul i j k p ≫ (first A B h k).hom := by
  apply (cancel_epi ((ρ_ (A.obj i)).hom ⊗ₘ (ρ_ (A.obj j)).hom)).mp
  simp only [first,join,mix,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom]
  rw [← Category.assoc,tensorHom_comp_tensorHom,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,
    ← id_tensorHom,← id_tensorHom,tensorμ_natural_assoc,tensorHom_comp_tensorHom,B.units,
    rightUnitor_monoidal,Category.assoc,Category.assoc,← rightUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc]
  simp [tensorHom_def]
  monoidal

theorem second_mul (i j k : H) (p : i+j=k) :
    ((second A B h i).hom ⊗ₘ (second A B h j).hom) ≫
      (join A B h).mul (0,i) (0,j) (0,k) (Prod.ext (zero_add _) p) =
        B.mul i j k p ≫ (second A B h k).hom := by
  apply (cancel_epi ((λ_ (B.obj i)).hom ⊗ₘ (λ_ (B.obj j)).hom)).mp
  simp only [second,join,mix,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  rw [← Category.assoc,tensorHom_comp_tensorHom,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,
    ← tensorHom_id,← tensorHom_id,tensorμ_natural_assoc,tensorHom_comp_tensorHom,A.units,
    leftUnitor_monoidal,Category.assoc,Category.assoc,← leftUnitor_naturality_assoc,
    Iso.hom_inv_id_assoc]
  simp [tensorHom_def']

#print axioms first_mul
#print axioms second_mul
end MonsterRoute.OppositeTensor.Phases
