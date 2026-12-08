import PrimeRays
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The phase calculation. The residue input here is the constant
coefficient written as a sum of products of individual Fourier terms.
Neither the signs nor primitive-row multiplicities are normalized away. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime]

/-- The untwisted vacuum pole against the first torsion coefficient.
At b = 0 this expression is zero, so include that index for convenience. -/
def horizontal (r : ZMod p) : ℂ :=
  ∑ b : ZMod p, (ZMod.stdAddChar (b*r) + ZMod.stdAddChar (b*(-r)) - 2)

theorem vacuum_sum {r : ZMod p} (hr : r ≠ 0) :
    horizontal r = -2 * (p : ℂ) := by
  unfold horizontal
  rw [sum_sub_distrib, sum_add_distrib,
    sum_mulShift r (ZMod.isPrimitive_stdAddChar p),
    sum_mulShift (-r) (ZMod.isPrimitive_stdAddChar p)]
  simp [hr, ZMod.card]
  ring

/-- The polar trace coefficient at depth k, with its actual phase. -/
def polar (m : ZMod p → ℕ → ℕ) (a b : ZMod p) (k : ℕ) : ℂ :=
  m a k * ZMod.stdAddChar (-(b * (k : ZMod p) / a))

/-- One geometric series. Use r for x and -r for q/x. -/
def branch (m : ZMod p → ℕ → ℕ) (r a b : ZMod p) : ℂ :=
  ∑ d ∈ Ico 1 p,
    if d * (r*a).val < p then
      polar m a b (d * (r*a).val) * (d * ZMod.stdAddChar (b * r * (d : ZMod p)))
    else 0

theorem cancel_phase (m : ZMod p → ℕ → ℕ) (r a b : ZMod p)
    (ha : a ≠ 0) (d : ℕ) :
    polar m a b (d * (r*a).val) * (d * ZMod.stdAddChar (b*r*(d : ZMod p))) =
      ((d * m a (d * (r*a).val) : ℕ) : ℂ) := by
  have eq : -(b * ((↑(d * (r*a).val : ℕ)) : ZMod p) / a) + b*r*(d : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    field_simp
    ring
  unfold polar
  rw [mul_mul_mul_comm, ← map_add_eq_mul, eq, map_zero_eq_one, mul_one, Nat.cast_mul]
  exact mul_comm _ _

theorem branch_sum (m : ZMod p → ℕ → ℕ) (r : ZMod p) :
    (∑ a ∈ univ.erase (0 : ZMod p), ∑ b : ZMod p, branch m r a b) =
      (p : ℂ) * rays m r := by
  unfold rays
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have nz := (mem_erase.mp ha).1
  simp only [branch, cancel_phase m r a _ nz, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_mul]

theorem opposite (m : ZMod p → ℕ → ℕ) (dual : ∀ a k, m (-a) k = m a k)
    (r : ZMod p) : rays m (-r) = rays m r := by
  unfold rays
  refine sum_bij' (fun a _ => -a) (fun a _ => -a) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · intro a _
    simp only [neg_mul, mul_neg, dual]

/-- Residue before cancellation. Keeping both branches is essential at two. -/
def constantTerm (m : ZMod p → ℕ → ℕ) (r : ZMod p) : ℂ :=
  horizontal r + ∑ a ∈ univ.erase (0 : ZMod p), ∑ b : ZMod p,
    (branch m r a b + branch m (-r) a b)

theorem per_unit {m : ZMod p → ℕ → ℕ} (dual : ∀ a k, m (-a) k = m a k)
    {r : ZMod p} (hr : r ≠ 0) (h : constantTerm m r = 0) :
    rays m r = 1 := by
  unfold constantTerm at h
  simp only [vacuum_sum hr, sum_add_distrib, branch_sum, opposite m dual r] at h
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have eq : (rays m r : ℂ) = 1 := by
    apply mul_left_cancel₀ nz
    linear_combination h / 2
  exact_mod_cast eq

theorem forced_pole {m : ZMod p → ℕ → ℕ} (dual : ∀ a k, m (-a) k = m a k)
    (residue : ∀ r, r ≠ 0 → constantTerm m r = 0)
    {a : ZMod p} (ha : a ≠ 0) {k : ℕ} (pos : 0 < k) (lt : k < p) :
    m a k = if k = 1 then 1 else 0 :=
  polar_part (fun r hr => per_unit dual hr (residue r hr)) ha pos lt

#print axioms vacuum_sum
#print axioms cancel_phase
#print axioms branch_sum
#print axioms opposite
#print axioms per_unit
#print axioms forced_pole
end MonsterRoute.Torsion
