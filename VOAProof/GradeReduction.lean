import GradeAction
import GradeSection

/-! Splitting reduces to fixed-input induction at smaller orders.
The hypothesis on an induced epi lists the categorical premises of
McRae O5 on its source and the two projectors. In a primitive grade
only the neutral case of this hypothesis is needed, after translation. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.MonoidalPreadditive CategoryTheory.MonoidalLinear
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {X Y A B Z W : C}
set_option maxHeartbeats 1500000

theorem epi_shift (i : Y ⊗ X ≅ 𝟙_ C) (f : Z ⟶ W) [Epi f] : Epi (X ◁ f) := by
  refine ⟨?_⟩
  intro T g h eq
  let e := (β_ X Y) ≪≫ i
  apply cancel e
  have r : (Y ◁ (X ◁ f)) ≫ (Y ◁ g) = (Y ◁ (X ◁ f)) ≫ (Y ◁ h) := by
    rw [← whiskerLeft_comp,← whiskerLeft_comp,eq]
  have u : Epi (Y ◁ (X ◁ f)) := by
    have d : Y ◁ (X ◁ f) = (remove i Z).hom ≫ f ≫ (remove i W).inv := by
      rw [← Category.assoc,← remove_natural,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [d]
    infer_instance
  exact (cancel_epi _).mp r

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {n : ℕ} [NeZero n] {ζ : ℂ} (i : Y ⊗ X ≅ 𝟙_ C)

omit [BraidedCategory C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem absorb (t : End W) (p : W ⟶ W) (hp : p ≫ t = p) :
    p ≫ part ζ t (0 : Fin n) = p := by
  have step (k : ℕ) : p ≫ (t^k : End W) = p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,End.mul_def,← Category.assoc,hp,ih]
  unfold part
  rw [Linear.comp_smul,Preadditive.comp_sum]
  simp only [Fin.val_zero,pow_zero,inv_one,one_pow,one_smul,step,Finset.sum_const,
    Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- These equations suffice for the categorical part of the fixed-input
argument. The VOA realization must supply induction, the field comparison,
underlying surjectivity, and rationality for the indicated power. -/
def FixedInput (A : C) (g : A ⟶ A) : Prop :=
  ∀ {Z W : C} (f : Z ⟶ W) [Epi f] (p : End (A ⊗ Z)) (q : End (A ⊗ W)),
    p ≫ p = p → q ≫ q = q → p ≫ (A ◁ f) = (A ◁ f) ≫ q →
    (∀ a : A ⊗ (A ⊗ Z) ⟶ A ⊗ Z, a ≫ p = (A ◁ p) ≫ a) →
    (A ◁ p) ≫ loop A (A ⊗ Z) ≫ (g ▷ (A ⊗ Z)) = A ◁ p →
    ∃ s, s ≫ (A ◁ f) = q

theorem split_all (root : IsPrimitiveRoot ζ n) (per : Period X n)
    (ι : 𝟙_ C ⟶ A) (ε : A ⟶ 𝟙_ C) (retract : ι ≫ ε = 𝟙 _)
    (neutralA : loop X A = 𝟙 _)
    {P : ℕ → C} (zero : P 0 ≅ 𝟙_ C)
    (step : ∀ k, Nonempty (P k ⊗ X ≅ P (k+1)))
    (put : ∀ k : Fin n, P k.val ⟶ A) (get : ∀ k : Fin n, A ⟶ P k.val)
    (split : ∑ k, get k ≫ put k = 𝟙 A)
    (g : Fin n → (A ⟶ A))
    (phase : ∀ j k, put k ≫ g j = ((ζ^j.val)^k.val)⁻¹ • put k)
    (unit : FixedInput A (g 0))
    (cases : ∀ j : Fin n, FixedInput A (g j) ∨
      (∀ T : C, part ζ (grade i T) j ≠ 0 →
        ∃ B D : C, Nonempty (D ⊗ B ≅ 𝟙_ C) ∧ grade i B = (ζ^j.val)⁻¹ • 𝟙 B))
    (f : Z ⟶ W) [Epi f] : ∃ s, s ≫ f = 𝟙 _ := by
  have nz (j : Fin n) := pow_ne_zero j.val (root.ne_zero (NeZero.ne n))
  have lift {Z W : C} (f : Z ⟶ W) [Epi f] (j : Fin n) (h : FixedInput A (g j)) :
      ∃ s, s ≫ f = part ζ (grade i W) j := by
    obtain ⟨s,hs⟩ := h f (part ζ (grade i _) j) (part ζ (grade i _) j)
      (square root _ (grade_pow i _ per) j) (square root _ (grade_pow i _ per) j)
      (through (A ◁ f) (naturality i _) ζ j).symm (fun a => action i neutralA a j)
      (cancel_phase i zero step (nz j) _ (eigen root _ (grade_pow i _ per) j)
        put get split _ (phase j))
    rw [projection_tensor i neutralA] at hs
    exact descend ι ε retract f _ s hs
  apply assemble root (grade i W) f
  intro j
  rcases cases j with direct | move
  · exact lift f j direct
  by_cases h : part ζ (grade i W) j = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨B,D,⟨e⟩,hb⟩ := move W h
  let p := part ζ (grade i W) j
  have neu := shift i p (nz j) (eigen root _ (grade_pow i W per) j) hb
  let := epi_shift e f
  obtain ⟨b,eq⟩ := lift (B ◁ f) 0 unit
  apply translate e f p ((B ◁ p) ≫ b)
  rw [Category.assoc,eq,absorb _ _ neu]

#print axioms split_all
end MonsterRoute.OppositeTensor.Grade
