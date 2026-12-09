import GradeContract

/-! Split every epimorphism from the neutral lift and a single
nonzero pairing for each occupied grade. This is the vacuum summand
argument. The dual need not be simple or assigned a grade. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {H K A Z W : C} {n : ℕ} [NeZero n] {ζ : ℂ}
    (i : K ⊗ H ≅ 𝟙_ C)
set_option maxHeartbeats 1900000

def NeutralLift (i : K ⊗ H ≅ 𝟙_ C) (ζ : ℂ) (n : ℕ) [NeZero n] : Prop :=
  ∀ {Z W : C} (f : Z ⟶ W) [Epi f], ∃ b, b ≫ f = part ζ (grade i W) (0 : Fin n)

/-- Only the identity automorphism enters the fixed-input theorem. -/
theorem neutral_lift (root : IsPrimitiveRoot ζ n) (per : Period H n)
    (ι : 𝟙_ C ⟶ A) (ε : A ⟶ 𝟙_ C) (retract : ι ≫ ε = 𝟙 _)
    (neutralA : loop H A = 𝟙 _)
    {P : ℕ → C} (zero : P 0 ≅ 𝟙_ C)
    (step : ∀ k, Nonempty (P k ⊗ H ≅ P (k+1)))
    (put : ∀ k : Fin n, P k.val ⟶ A) (get : ∀ k : Fin n, A ⟶ P k.val)
    (split : ∑ k, get k ≫ put k = 𝟙 A)
    (fixed : FixedInput A (𝟙 A)) : NeutralLift i ζ n := by
  intro Z W f hf
  let j : Fin n := 0
  have nz := pow_ne_zero j.val (root.ne_zero (NeZero.ne n))
  obtain ⟨b,hb⟩ := fixed f (part ζ (grade i _) j) (part ζ (grade i _) j)
    (square root _ (grade_pow i _ per) j) (square root _ (grade_pow i _ per) j)
    (through (A ◁ f) (naturality i _) ζ j).symm (fun a => action i neutralA a j)
    (cancel_phase i zero step nz _ (eigen root _ (grade_pow i _ per) j)
      put get split _ (by intro k; simp [j]))
  rw [projection_tensor i neutralA] at hb
  exact descend ι ε retract f _ b hb

theorem vacuum_split (root : IsPrimitiveRoot ζ n) (lift : NeutralLift i ζ n)
    (preserve : ∀ {Z W : C} (Y : C) (f : Z ⟶ W) [Epi f], Epi (Y ◁ f))
    (pair : ∀ (W : C) (j : Fin n), part ζ (grade i W) j ≠ 0 →
      ∃ (X Y : C) (e : X ⊗ Y ⟶ 𝟙_ C), Epi e ∧ (grade i X ▷ Y) ≫ e = ζ^j.val • e)
    (f : Z ⟶ W) [Epi f] : ∃ b, b ≫ f = 𝟙 _ := by
  have un : part ζ (grade i (𝟙_ C)) (0 : Fin n) = 𝟙 _ := by
    have eq := neutral i (Z := 𝟙_ C) (by simp [loop])
    have h := absorb (ζ := ζ) (n := n) (grade i (𝟙_ C)) (𝟙 _) (by rw [eq,Category.id_comp])
    rwa [Category.id_comp] at h
  apply assemble root (grade i W) f
  intro j
  by_cases z : part ζ (grade i W) j = 0
  · exact ⟨0,by simp [z]⟩
  obtain ⟨X,Y,e,he,wt⟩ := pair W j z
  obtain ⟨u,hu⟩ := lift e
  obtain ⟨v,hv⟩ := insert e u (hu.trans un) W
  let _ := preserve Y f
  obtain ⟨r,hr⟩ := lift (Y ◁ f)
  refine ⟨v ≫ (X ◁ r) ≫ contract e Z, ?_⟩
  rw [Category.assoc,Category.assoc,contract_natural,← Category.assoc (X ◁ r),
    ← whiskerLeft_comp,hr,contract_project i root j e wt,← Category.assoc,hv,Category.id_comp]

#print axioms neutral_lift
#print axioms vacuum_split
end MonsterRoute.OppositeTensor.Grade
