import TensorScalar
import Mathlib.GroupTheory.OrderOfElement

/-! Invertible objects of coprime periods centralize each other. The
argument works with categorical scalars, including non-field scalars. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {X Y Z U : C} {s t : End (𝟙_ C)}

def loop (X Y : C) := (β_ X Y).hom ≫ (β_ Y X).hom

theorem swap (h : loop X Y = act s _) : loop Y X = act s _ := by
  apply (cancel_epi (β_ X Y).hom).mp
  rw [← natural,← h]
  simp only [loop,Category.assoc]

theorem transport (i : X ≅ Y) (h : loop X Z = act s _) : loop Y Z = act s _ := by
  apply (cancel_epi (i.hom ▷ Z)).mp
  rw [← natural,← h]
  unfold loop
  rw [braiding_naturality_left_assoc,braiding_naturality_right,Category.assoc]

theorem product (h : loop X Z = act s _) (k : loop Y Z = act t _) :
    loop (X ⊗ Y) Z = act (t*s) _ := by
  unfold loop at *
  rw [braiding_tensor_left_hom,braiding_tensor_right_hom]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ X Z).hom ▷ Y),← comp_whiskerRight,h,at_right,
    ← natural_assoc,← natural_assoc,← natural_assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc (X ◁ _),← whiskerLeft_comp,k,at_left,← natural_assoc,
    Iso.hom_inv_id,Category.comp_id,times]

def Period (X : C) (n : ℕ) : Prop :=
  ∃ T : ℕ → C, Nonempty (T 0 ≅ 𝟙_ C) ∧
     (∀ k, Nonempty (T k ⊗ X ≅ T (k+1))) ∧ Nonempty (T n ≅ 𝟙_ C)

theorem loop_unit : loop (𝟙_ C) Z = 𝟙 _ := by simp [loop]

theorem periodic {n : ℕ} (p : Period X n) (i : Z ⊗ U ≅ 𝟙_ C)
    (h : loop X Z = act s _) : s^n = 1 := by
  obtain ⟨T,⟨zero⟩,step,⟨last⟩⟩ := p
  have a (k : ℕ) : loop (T k) Z = act (s^k) _ := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact transport zero.symm (by rw [loop_unit,unit])
    | succ k ih =>
      rw [pow_succ']
      exact transport (step k).some (product ih h)
  have e := transport last (a n)
  rw [loop_unit] at e
  apply faithful _ _ i
  apply (cancel_epi (λ_ Z).hom).mp
  rw [← natural,← e,unit,Category.id_comp,Category.comp_id]

def inverseProduct (i : X ⊗ Y ≅ 𝟙_ C) (j : Z ⊗ U ≅ 𝟙_ C) :
    (X ⊗ Z) ⊗ (U ⊗ Y) ≅ 𝟙_ C :=
  (α_ X Z (U ⊗ Y)) ≪≫ whiskerLeftIso X ((α_ Z U Y).symm ≪≫
    whiskerRightIso j Y ≪≫ (λ_ Y)) ≪≫ i

theorem coprime {m n : ℕ} (d : Nat.Coprime m n)
    (i : X ⊗ Y ≅ 𝟙_ C) (j : Z ⊗ U ≅ 𝟙_ C) (p : Period X m) (q : Period Z n) :
    (β_ X Z).hom ≫ (β_ Z X).hom = 𝟙 _ := by
  obtain ⟨a,h⟩ := scalar (inverseProduct i j) (loop X Z)
  have e : orderOf a ∣ m := orderOf_dvd_of_pow_eq_one (periodic p j h.symm)
  have f : orderOf a ∣ n := orderOf_dvd_of_pow_eq_one (periodic q i (swap h.symm))
  have g : orderOf a ∣ 1 := d.gcd_eq_one ▸ Nat.dvd_gcd e f
  have z : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one g)
  rw [z,unit] at h
  exact h.symm

#print axioms coprime
end MonsterRoute.OppositeTensor
