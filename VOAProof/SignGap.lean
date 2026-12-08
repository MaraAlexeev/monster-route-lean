import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A positive gap between the sum over a binary subgroup and
the sum over a disjoint coset. Expand in sign characters. Strictness
follows by testing the very same expansion on the point mass at one. -/
noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1000000
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable (χ : ι → G →* ℝ)

def kernelValue (t : ι → ℝ) (x : G) : ℝ :=
  ∏ i, ((1-t i)/2 * χ i x + (1+t i)/2)

def signProduct (s : Finset ι) (x : G) : ℝ := ∏ i ∈ s, χ i x

def mass (t : ι → ℝ) (s : Finset ι) : ℝ :=
  (∏ i ∈ s, (1-t i)/2) * ∏ i ∈ univ \ s, (1+t i)/2

theorem expand_kernel (t : ι → ℝ) (x : G) :
    kernelValue χ t x = ∑ s ∈ (univ : Finset ι).powerset, mass t s * signProduct χ s x := by
  rw [kernelValue,prod_add]
  refine sum_congr rfl fun s _ => ?_
  rw [mass,signProduct,prod_mul_distrib]
  ring

variable (E : Subgroup G) [Fintype E]

def difference (x : G) (f : G → ℝ) := ∑ y : E, (f y - f (x*y))

theorem expand_difference (t : ι → ℝ) (x : G) :
    difference E x (kernelValue χ t) =
      ∑ s ∈ (univ : Finset ι).powerset, mass t s * difference E x (signProduct χ s) := by
  unfold difference
  simp_rw [expand_kernel,← sum_sub_distrib,mul_sum,← mul_sub]
  rw [sum_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem product_mul (s : Finset ι) (x y : G) :
    signProduct χ s (x*y) = signProduct χ s x * signProduct χ s y := by
  simp [signProduct,prod_mul_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem sign_nonneg (sign : ∀ i x, χ i x = 1 ∨ χ i x = -1) (x : G) (s : Finset ι) :
    0 ≤ difference E x (signProduct χ s) := by
  have square : (signProduct χ s x)^2 = 1 := by
    rw [signProduct,← prod_pow]
    exact prod_eq_one (fun i _ => by rcases sign i x with h|h <;> rw [h] <;> norm_num)
  have le : signProduct χ s x ≤ 1 := by nlinarith
  unfold difference
  simp_rw [product_mul,sum_sub_distrib,← mul_sum,← one_sub_mul]
  refine mul_nonneg (sub_nonneg.mpr le) ?_
  by_cases h : ∀ y : E, signProduct χ s y = 1
  · simp [h]
  push Not at h
  obtain ⟨y,hy⟩ := h
  let A := ∑ z : E, signProduct χ s z
  have e : signProduct χ s y * A = A := by
    unfold A
    rw [mul_sum]
    simp_rw [← product_mul]
    exact Equiv.sum_comp (Equiv.mulLeft y) (fun z : E => signProduct χ s z)
  have z : A = 0 := (mul_eq_zero.mp (show (signProduct χ s y - 1)*A = 0 by
    rw [sub_mul,e,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hy)
  exact le_of_eq z.symm

theorem sign_gap (sign : ∀ i x, χ i x = 1 ∨ χ i x = -1)
    (sep : ∀ x, (∀ i, χ i x = 1) → x = 1)
    (x : G) (outside : x ∉ E) (t : ι → ℝ) (small : ∀ i, -1 < t i ∧ t i < 1) :
    0 < difference E x (kernelValue χ t) := by
  classical
  have zero (z : G) (ne : z ≠ 1) : kernelValue χ (fun _ => 0) z = 0 := by
    have h : ¬ ∀ i, χ i z = 1 := fun e => ne (sep _ e)
    push Not at h
    obtain ⟨i,h⟩ := h
    exact prod_eq_zero (mem_univ i) (by rw [(sign i z).resolve_left h]; norm_num)
  have one : kernelValue χ (fun _ => 0) 1 = 1 := by
    unfold kernelValue
    apply prod_eq_one
    intro i _
    rw [map_one]
    norm_num
  have gap : difference E x (kernelValue χ (fun _ => 0)) = 1 := by
    have h (y : E) : x*y.val ≠ 1 := by
      intro e
      exact outside ((eq_inv_of_mul_eq_one_left e).symm ▸ E.inv_mem y.property)
    unfold difference
    simp_rw [zero _ (h _),sub_zero]
    rw [sum_eq_single (1:E)]
    · exact one
    · exact fun y _ ne => zero _ (fun e => ne (Subtype.ext e))
    · simp
  have pos : ∃ s ∈ (univ : Finset ι).powerset, 0 < difference E x (signProduct χ s) := by
    by_contra! no
    rw [expand_difference,sum_eq_zero (fun s hs => mul_eq_zero_of_right _
      (le_antisymm (no s hs) (sign_nonneg χ E sign x s)))] at gap
    norm_num at gap
  obtain ⟨s,hs,gt⟩ := pos
  have m (u : Finset ι) : 0 < mass t u := mul_pos
    (prod_pos fun i _ => div_pos (sub_pos.mpr (small i).2) (by norm_num))
    (prod_pos fun i _ => div_pos (by linarith [(small i).1]) (by norm_num))
  rw [expand_difference]
  exact sum_pos' (fun u _ => mul_nonneg (m u).le (sign_nonneg χ E sign x u))
    ⟨s,hs,mul_pos (m s) gt⟩

#print axioms sign_gap
end MonsterRoute.Modular
end
