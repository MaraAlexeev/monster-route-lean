import GradeVacuum

/-! The delta identity for a single Galois arrow supplies sections
after Fourier projection on opposite labels. The second projection
can be moved to the output by equivariance of multiplication. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalLinear CategoryTheory.MonoidalPreadditive
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    {A B : C} {n : ℕ} [NeZero n] {ζ : ℂ}
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem fixed_part (root : IsPrimitiveRoot ζ n) (t : End A) (j : Fin n) (f : B ⟶ A)
    (h : f ≫ t = ζ^j.val • f) : f ≫ part ζ t j = f := by
  have nz := pow_ne_zero j.val (root.ne_zero (NeZero.ne n))
  have p (k : ℕ) : f ≫ (t^k : End A) = (ζ^j.val)^k • f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,End.mul_def,← Category.assoc,h,Linear.smul_comp,ih,smul_smul,pow_succ']
  have e (k : ℕ) : f ≫ ((ζ^j.val)⁻¹ ^ k • (t^k : End A)) = f := by
    rw [Linear.comp_smul,p,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz),one_smul]
  unfold part
  rw [Linear.comp_smul,Preadditive.comp_sum]
  simp only [e,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem delta (t : End A) (m : A ⊗ A ⟶ A) (c : B ⟶ A ⊗ A) (u : B ⟶ A)
    (d : ∀ k : ℕ, k < n → c ≫ (A ◁ (t^k : End A)) ≫ m =
      if k = 0 then (n:ℂ) • u else 0) (j : Fin n) :
    c ≫ (A ◁ part ζ t j) ≫ m = u := by
  unfold part
  rw [whiskerLeft_smul,whiskerLeft_sum,Linear.smul_comp,Linear.comp_smul,
    Preadditive.sum_comp,Preadditive.comp_sum,Finset.sum_eq_single 0]
  · rw [pow_zero,one_smul,d 0 (NeZero.pos n),ite_eq_left rfl,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  · intro k hk ne
    rw [whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,d k (Finset.mem_range.mp hk),
      ite_eq_right ne,smul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (NeZero.pos n))).elim

theorem move_to_zero (root : IsPrimitiveRoot ζ n) (t : End A) (per : t^n = 1)
    (m : A ⊗ A ⟶ A) (aut : (t ▷ A) ≫ (A ◁ t) ≫ m = m ≫ t)
    (i j : Fin n) (opp : (ζ^i.val)⁻¹ = ζ^j.val) :
    (part ζ t i ▷ A) ≫ (A ◁ part ζ t j) ≫ m =
      (A ◁ part ζ t j) ≫ m ≫ part ζ t (0 : Fin n) := by
  let F := (A ◁ part ζ t j) ≫ m
  have h : F ≫ t = ζ^j.val • ((t ▷ A) ≫ F) := by
    unfold F
    rw [Category.assoc,← aut,whisker_exchange_assoc,← Category.assoc (A ◁ _),
      ← whiskerLeft_comp,eigen root _ per,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]
  have p (k : ℕ) : F ≫ (t^k : End A) = (ζ^j.val)^k • (((t^k : End A) ▷ A) ≫ F) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',End.mul_def,← Category.assoc,ih,Linear.smul_comp,Category.assoc,h,
        Linear.comp_smul,smul_smul,pow_succ,comp_whiskerRight,Category.assoc]
  rw [← Category.assoc (A ◁ part ζ t j) m]
  change (part ζ t i ▷ A) ≫ F = F ≫ part ζ t 0
  unfold part
  rw [smul_whiskerRight,sum_whiskerRight,Linear.smul_comp,Linear.comp_smul,
    Preadditive.sum_comp,Preadditive.comp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Fin.val_zero,pow_zero,inv_one,one_pow,one_smul,p,smul_whiskerRight,
    Linear.smul_comp,opp]

#print axioms fixed_part
#print axioms delta
#print axioms move_to_zero
end MonsterRoute.OppositeTensor.Grade
