import InvertedIterate
import NativeJacobi
import VOA.Core.WeakAssoc

/-! What an adjoint must do to the iterate in fractional Jacobi.
The pairing is arbitrary and the cutoff only bounds the three
nonnegative descendant orders. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

open Fractional
variable {N : Type} [AddCommGroup N] [Module ℂ N] {n : ℕ}
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {Z : A →ₗ[ℂ] ℤ → End ℂ N}
    {P : N →ₗ[ℂ] M →ₗ[ℂ] ℂ}

def idx (n : ℕ) (p k : ℤ) (a : ℕ) := (2*p-2-a)*n-k

def Adjoint (V : VertexOperatorAlgebra A) (n : ℕ) (Y : A →ₗ[ℂ] ℤ → End ℂ M)
    (Z : A →ₗ[ℂ] ℤ → End ℂ N) (P : N →ₗ[ℂ] M →ₗ[ℂ] ℂ) : Prop :=
  ∀ (p : ℤ) u, u ∈ V.grading p → ∀ (k : ℤ) (D : ℕ), p < D → ∀ f x,
    P (Z u k f) x = negOnePow p * ∑ a ∈ range D, P f (Y (H V a u) (idx n p k a) x)

def sign (p q l : ℤ) := -(negOnePow p * negOnePow q * negOnePow l)

theorem sign_iterate (p q l : ℤ) (i : ℕ) :
    negOnePow (p+q-(l+i)-1) = sign p q l * (-1:ℂ)^i := by
  have t := negOnePow_succ (p+q-(l+i)-1)
  rw [sub_add_cancel,sub_eq_add_neg,negOnePow_add',negOnePow_neg',
    negOnePow_add',negOnePow_add',negOnePow_natCast] at t
  rw [← sub_eq_add_neg] at t
  unfold sign
  linear_combination t

def readMode (Y : A →ₗ[ℂ] ℤ → End ℂ M) (h : M →ₗ[ℂ] ℂ) (x : M) (k : ℤ) :
    A →ₗ[ℂ] ℂ where
  toFun u := h (Y u k x)
  map_add' := by simp
  map_smul' := by simp

theorem right_box (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (x : M) (l k m : ℤ) (D : ℕ) (lt : p+q-l-1 < D) :
    (∑ᶠ i, Native.right n V Y u v x l k m i) =
      ∑ i ∈ range D, Native.right n V Y u v x l k m i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change i ∈ range D
  rw [mem_range]
  by_contra! ge
  have h := V.smul_mem_grading hu hv (l+i)
  rw [V.positivity _ (by omega),Submodule.mem_bot] at h
  exact hi (by simp [Native.right,h])

theorem right_change [NeZero n] (adj : Adjoint V n Y Z P)
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (x : M) (f : N) (l k m : ℤ) (D : ℕ) (lt : p+q-l-1 < D) :
    P (∑ᶠ i, Native.right n V Z u v f l k m i) x =
    sign p q l * ∑ a ∈ range D, ∑ b ∈ range D,
      P f (∑ᶠ i, Native.right n V Y (H V a u) (H V b v) x l
        (idx n p (l*n+k) a) (idx n q (l*n+m) b) i) := by
  let R := fun t : ℕ => readMode Y (P f) x ((2*(p+q-l-1)-2-t)*n-k-m)
  rw [right_box hu hv _ _ _ _ D lt,map_sum,LinearMap.sum_apply]
  refine Eq.trans ?_ ((congrArg (fun z : ℂ => sign p q l * z)
    (change_iterate hu hv l D lt ((k:ℂ)/n) R)).trans ?_)
  · rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Native.right,map_smul,LinearMap.smul_apply,adj _ _ (V.smul_mem_grading hu hv _) _ D
      (by omega),sign_iterate,smul_eq_mul,smul_eq_mul]
    have e (t : ℕ) : idx n (p+q-(l+i)-1) (k+m-i*n) t =
        (2*(p+q-l-1)-2-((i+t:ℕ):ℤ))*n-k-m := by unfold idx;push_cast;ring
    simp only [e,R,readMode,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [right_box (grade hu a) (grade hv b) _ _ _ _ D (by omega),map_sum]
  refine sum_congr rfl fun r _ => ?_
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have c : (idx n p (l*n+k) a:ℂ)/n = 2*p-l-2-a-(k:ℂ)/n := by
    unfold idx;push_cast;field_simp;ring
  have e : idx n p (l*n+k) a + idx n q (l*n+m) b - r*n =
      (2*(p+q-l-1)-2-((a+b+r:ℕ):ℤ))*n-k-m := by unfold idx;push_cast;ring
  rw [Native.right,map_smul,c,e]
  rfl

#print axioms right_change
end MonsterRoute.Opposite
end
