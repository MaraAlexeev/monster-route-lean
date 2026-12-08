import PhaseProduct

/-! Multiplication on a mixed extension. The two factors need only
centralize one another. Their own self-braidings can be nontrivial. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor.Phases
universe v u w w'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G] {H : Type w'} [AddCommGroup H]
    {X Y Z U : C}

theorem interchange (h : (β_ X U).hom ≫ (β_ U X).hom = 𝟙 _) :
    (β_ (X ⊗ Y) (Z ⊗ U)).hom ≫ tensorμ Z U X Y =
      tensorμ X Y Z U ≫ ((β_ X Z).hom ⊗ₘ (β_ Y U).hom) := by
  have e : (β_ U X).hom = (β_ X U).inv := by
    apply (cancel_epi (β_ X U).hom).mp
    rw [h,Iso.hom_inv_id]
  simp [tensorμ, e, tensorHom_def]

variable (A : Phases C G) (B : Phases C H)

def Central : Prop := ∀ i j, (β_ (A.obj i) (B.obj j)).hom ≫
    (β_ (B.obj j) (A.obj i)).hom = 𝟙 _

def mix (i j k : G × H) (p : i+j=k) :=
  tensorμ (A.obj i.1) (B.obj i.2) (A.obj j.1) (B.obj j.2) ≫
    (A.mul i.1 j.1 k.1 (congrArg Prod.fst p) ⊗ₘ B.mul i.2 j.2 k.2 (congrArg Prod.snd p))

def join (h : Central A B) : Phases C (G × H) where
  obj i := A.obj i.1 ⊗ B.obj i.2
  one := (λ_ (𝟙_ C)).symm ≪≫ tensorIso A.one B.one
  mul := mix A B
  left i := by
    dsimp only [mix,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Prod.fst_zero,Prod.snd_zero]
    rw [comp_whiskerRight,Category.assoc,tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom,A.left,B.left,← tensor_left_unitality]
  right i := by
    dsimp only [mix,Iso.trans_hom,Iso.symm_hom,tensorIso_hom,Prod.fst_zero,Prod.snd_zero]
    rw [whiskerLeft_comp,Category.assoc,tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom,A.right,B.right,← tensor_right_unitality]
  assoc i j k a b c p q r t := by
    unfold mix
    rw [comp_whiskerRight,Category.assoc,tensorμ_natural_left_assoc,
      tensorHom_comp_tensorHom,A.assoc _ _ _ _ b.1 _ _ (congrArg Prod.fst q) _
        (congrArg Prod.fst t), B.assoc _ _ _ _ b.2 _ _ (congrArg Prod.snd q) _
        (congrArg Prod.snd t), ← tensorHom_comp_tensorHom,tensor_associativity_assoc,
      whiskerLeft_comp,Category.assoc,tensorμ_natural_right_assoc,tensorHom_comp_tensorHom]
  comm i j k p q := by
    unfold mix
    rw [← Category.assoc,interchange (h _ _),Category.assoc,
      tensorHom_comp_tensorHom,A.comm _ _ _ (congrArg Prod.fst p),B.comm _ _ _ (congrArg Prod.snd p)]

variable [Balanced C]

theorem central_of_coprime (a : A.Onto) (b : B.Onto) {m n : ℕ} (d : Nat.Coprime m n)
    (g : ∀ i : G, m • i = 0) (f : ∀ j : H, n • j = 0) : Central A B :=
  fun i j => coprime d (A.inverse a i) (B.inverse b j)
    (A.period a i (g i)) (B.period b j (f j))

theorem join_strong (a : A.Onto) (b : B.Onto) (h : Central A B) (i j k : G × H)
    (p : i+j=k) : IsIso ((join A B h).mul i j k p) := by
  let _ := A.strong a i.1 j.1 k.1 (congrArg Prod.fst p)
  let _ := B.strong b i.2 j.2 k.2 (congrArg Prod.snd p)
  change IsIso (mix A B i j k p)
  unfold mix tensorμ
  infer_instance

#print axioms join
#print axioms central_of_coprime
#print axioms join_strong
end MonsterRoute.OppositeTensor.Phases
