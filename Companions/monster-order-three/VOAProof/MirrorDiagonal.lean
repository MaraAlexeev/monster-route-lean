import MirrorConvolution
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The tensor product of two lists of fields uses Cauchy products,
so a composition appears to have two independent summation indices.
Testing against a homogeneous output in the first factor fixes their
sum. This leaves a single convolution of scalar matrix coefficients.
One formula reads the outer insertion's exponent, the other the inner
one. All indices here are powers, after removing the fractional parts. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Crossing
open TensorProduct
set_option maxHeartbeats 700000
variable {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (r : ℤ → P) (s : ℤ → Q) (f : ℤ → P → ℂ) (g : ℤ → Q → ℂ)
    (h : ℤ → (P ⊗[ℂ] Q) →ₗ[ℂ] ℂ)

def tensorCoeff (n : ℤ) := ∑ᶠ j, r j ⊗ₜ[ℂ] s (n-j)

theorem diagonal {p : ℤ}
    (lr : ∃ a, ∀ i, i < a → r i = 0) (ls : ∃ b, ∀ i, i < b → s i = 0)
    (pure : ∀ i x y, h i (x ⊗ₜ[ℂ] y) = ∑ᶠ j, f j x * g (i-j) y)
    (grade : ∀ j u, j+u ≠ p → f j (r u) = 0) (i k : ℤ) :
    h i (tensorCoeff r s k) =
      ∑ᶠ j, f (p-j) (r j) * g (i-(p-j)) (s (k-j)) := by
  obtain ⟨a,u⟩ := lr
  obtain ⟨b,v⟩ := ls
  have fin : Function.HasFiniteSupport (fun j => r j ⊗ₜ[ℂ] s (k-j)) := by
    apply (Set.finite_Icc a (k-b)).subset
    intro j hj
    by_contra no
    simp only [Set.mem_Icc] at no
    rcases lt_or_ge j a with e|e
    · exact hj (by simp [u j e])
    exact hj (by simp [v _ (by omega : k-j < b)])
  rw [tensorCoeff,map_finsum _ fin]
  refine finsum_congr fun j => ?_
  rw [pure]
  apply finsum_eq_single
  intro l ne
  rw [grade l j (by omega),zero_mul]

theorem inner_coeff {p : ℤ}
    (lr : ∃ a, ∀ i, i < a → r i = 0) (ls : ∃ b, ∀ i, i < b → s i = 0)
    (pure : ∀ i x y, h i (x ⊗ₜ[ℂ] y) = ∑ᶠ j, f j x * g (i-j) y)
    (grade : ∀ j u, j+u ≠ p → f j (r u) = 0) (t i : ℤ) :
    h (t-i) (tensorCoeff r s i) =
      conv (fun j => f (p-j) (r j)) (fun k => g (t-p-k) (s k)) i := by
  rw [diagonal r s f g h lr ls pure grade,conv]
  refine finsum_congr fun j => ?_
  rw [show t-i-(p-j) = t-p-(i-j) by ring]

theorem outer_coeff {p : ℤ}
    (lr : ∃ a, ∀ i, i < a → r i = 0) (ls : ∃ b, ∀ i, i < b → s i = 0)
    (pure : ∀ i x y, h i (x ⊗ₜ[ℂ] y) = ∑ᶠ j, f j x * g (i-j) y)
    (grade : ∀ j u, j+u ≠ p → f j (r u) = 0) (t i : ℤ) :
    h i (tensorCoeff r s (t-i)) =
      conv (fun j => f j (r (p-j))) (fun k => g k (s (t-p-k))) i := by
  let e : ℤ ≃ ℤ := ⟨fun j => p-j,fun j => p-j,fun j => by ring,fun j => by ring⟩
  rw [diagonal r s f g h lr ls pure grade,conv,← finsum_comp_equiv e]
  refine finsum_congr fun j => ?_
  simp only [e,Equiv.coe_fn_mk]
  rw [show p-(p-j) = j by ring,show t-i-(p-j) = t-p-(i-j) by ring]

theorem tensor_live (lr : ∃ a, ∀ i, i < a → r i = 0) (ls : ∃ b, ∀ i, i < b → s i = 0)
    (u : ∃ i, r i ≠ 0) (v : ∃ j, s j ≠ 0) : ∃ m, tensorCoeff r s m ≠ 0 := by
  obtain ⟨a,ha⟩ := lr
  obtain ⟨b,hb⟩ := ls
  obtain ⟨i,hi,li⟩ := Int.exists_least_of_bdd (P := fun k => r k ≠ 0)
    ⟨a,fun k h => le_of_not_gt (fun e => h (ha k e))⟩ u
  obtain ⟨j,hj,lj⟩ := Int.exists_least_of_bdd (P := fun k => s k ≠ 0)
    ⟨b,fun k h => le_of_not_gt (fun e => h (hb k e))⟩ v
  refine ⟨i+j,?_⟩
  rw [tensorCoeff,finsum_eq_single _ i,show i+j-i=j by ring]
  · obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hi
    intro e
    have t := congrArg (fun y => TensorProduct.lid ℂ Q (p.rTensor Q y)) e
    exact hj (by simpa [hp] using t)
  · intro k ne
    by_cases z : r k = 0
    · simp [z]
    have h := li k z
    have w : s (i+j-k) = 0 := by
      by_contra n
      have := lj _ n
      omega
    simp [w]

#print axioms tensor_live

#print axioms outer_coeff
#print axioms inner_coeff
end MonsterRoute.Reflection.Single.Crossing
end
