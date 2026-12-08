import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! The arithmetic after taking residues at a prime.
For a nonzero row a, m a k is the dimension at weight 1-k/p.
The positive geometric series at torsion point r contributes the
multiplicity at index d times the least residue of ra, weighted by d.
Only indices strictly between zero and p are polar. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

def rays (m : ZMod p → ℕ → ℕ) (r : ZMod p) : ℕ :=
  ∑ a ∈ univ.erase (0 : ZMod p), ∑ d ∈ Ico 1 p,
    if d * (r*a).val < p then d * m a (d * (r*a).val) else 0

/-- Reading the equation for the inverse of each row makes every pole
of depth k contribute at least k times its multiplicity. -/
theorem diagonal {m : ZMod p → ℕ → ℕ}
    (h : ∀ r, r ≠ 0 → rays m r = 1)
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (hk : k ∈ Ico 1 p) :
    k * m a k ≤ 1 := by
  rw [← h a⁻¹ (inv_ne_zero ha)]
  unfold rays
  apply le_trans _ (single_le_sum (f := fun b : ZMod p =>
    ∑ d ∈ Ico 1 p, if d * (a⁻¹*b).val < p then
      d * m b (d * (a⁻¹*b).val) else 0)
    (fun _ _ => Nat.zero_le _) (show a ∈ univ.erase (0 : ZMod p) by simp [ha]))
  simp only [inv_mul_cancel₀ ha, ZMod.val_one'' hp.out.ne_one, mul_one]
  have lt := (mem_Ico.mp hk).2
  simpa only [ite_eq_left lt] using
    (single_le_sum (f := fun d => if d < p then d * m a d else 0)
      (fun _ _ => Nat.zero_le _) hk)

theorem no_deeper {m : ZMod p → ℕ → ℕ}
    (h : ∀ r, r ≠ 0 → rays m r = 1)
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (hk : 1 < k) (lt : k < p) :
    m a k = 0 := by
  by_contra hn
  have bound := diagonal h ha (mem_Ico.mpr ⟨hk.le,lt⟩)
  have : k ≤ k * m a k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  omega

/-- All the polar coefficients, with no rationality assumption on traces. -/
theorem polar_part {m : ZMod p → ℕ → ℕ}
    (h : ∀ r, r ≠ 0 → rays m r = 1)
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (pos : 0 < k) (lt : k < p) :
    m a k = if k = 1 then 1 else 0 := by
  by_cases hk : k = 1
  · subst k
    simp only [ite_true]
    have eq := h a⁻¹ (inv_ne_zero ha)
    unfold rays at eq
    rw [sum_eq_single a, sum_eq_single 1] at eq
    · simpa only [inv_mul_cancel₀ ha, ZMod.val_one'' hp.out.ne_one,
        one_mul, ite_eq_left lt] using eq
    · intro d hd ne
      simp only [inv_mul_cancel₀ ha, ZMod.val_one'' hp.out.ne_one, mul_one]
      obtain ⟨lo,hi⟩ := mem_Ico.mp hd
      simp [no_deeper h ha (show 1 < d by omega) hi]
    · simp [lt]
    · intro b hb ne
      have nz := (mem_erase.mp hb).1
      have hu : (a⁻¹*b).val ≠ 0 := by
        simpa using mul_ne_zero (inv_ne_zero ha) nz
      have hv : (a⁻¹*b).val ≠ 1 := by
        rw [Ne, ZMod.val_eq_one hp.out.one_lt]
        intro he
        apply ne
        calc
          b = a * (a⁻¹*b) := (mul_inv_cancel_left₀ ha b).symm
          _ = a := by rw [he,mul_one]
      apply sum_eq_zero
      intro d hd
      split
      · rename_i hi
        have lo : 1 < d * (a⁻¹*b).val :=
          lt_of_lt_of_le (by omega : 1 < (a⁻¹*b).val)
            (Nat.le_mul_of_pos_left _ (mem_Ico.mp hd).1)
        rw [no_deeper h nz lo hi, mul_zero]
      · rfl
    · simp [ha]
  · rw [ite_eq_right hk]
    exact no_deeper h ha (by omega) lt

#print axioms diagonal
#print axioms no_deeper
#print axioms polar_part
end MonsterRoute.Torsion
