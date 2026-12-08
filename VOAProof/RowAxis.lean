import RowRatio
import Mathlib.Data.ZMod.Basic

/-! A holomorphic row identifies exactly the neutral labels. Fourier
sums of its columns give every desired grade, including a primitive
one at composite order. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
set_option maxHeartbeats 1800000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]
    {n : ℕ} [NeZero n] (D : RowData J)

open scoped Classical in
structure Axis (n : ℕ) [NeZero n] where
  P : Translation D
  H : ZMod n ↪ J
  zero : H 0 = 0
  advance : ∀ j, P.p (H j) = H (j+1)
  opp : ∀ j, D.dual (H j) = H (-j)
  flat : ∀ j, D.T (H j) = D.T 0
  source : ∀ y, ∑ j, D.S (H j) y = if y ∈ Set.range H then 1 else 0

namespace Axis
open scoped Classical
variable {D : RowData J} (B : Axis D n)

theorem rotate (f : J → ℂ) :
    ∑ j, f (B.P.p (B.H j)) = ∑ j, f (B.H j) := by
  simp only [B.advance]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun j => f (B.H j))

theorem first_step : D.d (B.P.p 0) 0 = 1 := by
  have e := B.rotate (fun x => D.S x 0)
  have s : ∑ j, D.S (B.H j) 0 = 1 := by
    rw [B.source,ite_eq_left ⟨0,B.zero⟩]
  simp only [B.P.scale,← sum_mul,s,one_mul] at e
  exact e

theorem first_row (j : ZMod n) : D.S 0 (B.H j) = D.S 0 0 := by
  have h (k : ℕ) : D.S (B.H k) 0 = D.S 0 0 := by
    induction k with
    | zero => rw [Nat.cast_zero,B.zero]
    | succ k ih => rw [Nat.cast_succ,← B.advance,B.P.scale,B.first_step,mul_one,ih]
  rw [D.transpose_S,D.dual_zero,B.opp,← ZMod.natCast_zmod_val (-j)]
  exact h _

theorem sum_column (x : J) (live : ∀ j, B.H j ≠ x) :
    ∑ j, D.S x (B.H j) = 0 := by
  have no : D.dual x ∉ Set.range B.H := by
    rintro ⟨j,e⟩
    apply live (-j)
    rw [← B.opp,e,D.invol]
  simp_rw [fun j => D.transpose_S x (B.H j),B.opp]
  exact (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun j => D.S (B.H j) (D.dual x))).trans
    ((B.source _).trans (ite_eq_right no))

theorem column (x : J) (j : ZMod n) :
    B.P.ratio x * D.S x (B.H (j+1)) = D.S x (B.H j) := by
  rw [D.character x (B.H (j+1)),D.character x (B.H j),B.first_row,B.first_row,
    mul_left_comm,← B.advance,B.P.change_column]

theorem neutral (x : J) : B.P.ratio x = 1 ↔ x ∈ Set.range B.H := by
  constructor
  · intro one
    by_contra no
    have h (k : ℕ) : D.S x (B.H k) = D.S x 0 := by
      induction k with
      | zero => rw [Nat.cast_zero,B.zero]
      | succ k ih =>
        have a := B.column x (k : ZMod n)
        rw [one,one_mul,ih] at a
        rw [Nat.cast_succ,a]
    have all (j : ZMod n) : D.S x (B.H j) = D.S x 0 := by
      rw [← ZMod.natCast_zmod_val j]
      exact h _
    have z := B.sum_column x (fun j e => no ⟨j,e⟩)
    simp only [all,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at z
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) (D.first_col x)) z
  · rintro ⟨j,rfl⟩
    have e : D.T (B.P.p 0) = D.T 0 := by
      rw [← B.zero,B.advance,B.flat,B.flat]
    rw [Translation.ratio,B.advance,B.flat,B.flat,e,div_self (mul_ne_zero (D.nz _) (D.nz _))]

/-- Any prescribed cyclic phase occurs. A nonzero Fourier sum exists
because multiplying by the inverse matrix recovers its coefficient at zero. -/
theorem occupied (w : ZMod n → ℂ) (one : w 0 = 1) (z : ℂ)
    (step : ∀ j, w (j+1) = z * w j) : ∃ x, B.P.ratio x = z := by
  let F (x : J) := ∑ j, w j * D.S x (B.H j)
  have live : ∃ x, F x ≠ 0 := by
    by_contra! van
    have e : ∑ x, D.R 0 x * F x = 1 := by
      simp only [F,mul_sum]
      rw [sum_comm]
      calc
        _ = ∑ j, w j * (D.R * D.S) 0 (B.H j) := by
          simp only [Matrix.mul_apply,mul_sum]
          exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
        _ = 1 := by
          have eq (j : ZMod n) : 0 = B.H j ↔ j = 0 := by
            rw [← B.zero,B.H.injective.eq_iff,eq_comm]
          simp [D.left,Matrix.one_apply,eq,one]
    simp [van] at e
  obtain ⟨x,h⟩ := live
  refine ⟨x,mul_right_cancel₀ h ?_⟩
  conv_lhs =>
    unfold F
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun j => w j * D.S x (B.H j))]
  unfold F
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  change B.P.ratio x * (w (j+1) * D.S x (B.H (j+1))) = _
  rw [step,← B.column x j]
  ring

#print axioms neutral
#print axioms occupied
end Axis
end MonsterRoute.Fusion.RowData
