import OppositeIterate

/-! Inversion interchanges the orders of multiplication. Both products
acquire the same overall sign as the collision. -/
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

theorem twice (adj : Adjoint V n Y Z P) (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (x : M) (f : N) (k m : ℤ) (D : ℕ) (dp : p < D) (dq : q < D) :
    P (Z u k (Z v m f)) x = negOnePow p * (negOnePow q *
      ∑ a ∈ range D, ∑ b ∈ range D,
        P f (Y (H V b v) (idx n q m b) (Y (H V a u) (idx n p k a) x))) := by
  rw [adj _ _ hu _ D dp]
  congr 1
  rw [mul_sum]
  simp_rw [fun y => adj _ _ hv m D dq f y]

theorem left_term (adj : Adjoint V n Y Z P) (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (x : M) (f : N) (l k m i : ℤ) (D : ℕ) (dp : p < D) (dq : q < D) :
    P (Native.left n Z Z u v f l k m i) x =
      sign p q l * ∑ a ∈ range D, ∑ b ∈ range D,
        P f (Native.left n Y Y (H V a u) (H V b v) x l
          (idx n p (l*n+k) a) (idx n q (l*n+m) b) i) := by
  simp only [Native.left,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [twice adj hu hv _ _ _ _ D dp dq,twice adj hv hu _ _ _ _ D dq dp,
    sum_comm (f := fun b a => P f (Y (H V a u) (idx n p (k+i*n) a)
      (Y (H V b v) (idx n q (l*n+m-i*n) b) x)))]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show idx n p (l*n+k-i*n) a = idx n p (l*n+k) a+i*n by unfold idx;ring,
    show idx n q (m+i*n) b = l*n+idx n q (l*n+m) b-i*n by unfold idx;ring,
    show idx n q (l*n+m-i*n) b = idx n q (l*n+m) b+i*n by unfold idx;ring,
    show idx n p (k+i*n) a = l*n+idx n p (l*n+k) a-i*n by unfold idx;ring]
  unfold sign
  linear_combination -(negOnePow i * cbz l i) * negOnePow p * negOnePow q *
    P f (Y (H V b v) (l*n+idx n q (l*n+m) b-i*n) (Y (H V a u) (idx n p (l*n+k) a+i*n) x)) *
    negOnePow_mul_self l

theorem left_change [NeZero n] (adj : Adjoint V n Y Z P)
    (tr : Column.Trunc Y) (tz : Column.Trunc Z)
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (x : M) (f : N) (l k m : ℤ) (D : ℕ) (dp : p < D) (dq : q < D) :
    P (∑ᶠ i, Native.left n Z Z u v f l k m i) x =
      sign p q l * ∑ a ∈ range D, ∑ b ∈ range D,
        P f (∑ᶠ i, Native.left n Y Y (H V a u) (H V b v) x l
          (idx n p (l*n+k) a) (idx n q (l*n+m) b) i) := by
  let F := fun a b => Native.left n Y Y (H V a u) (H V b v) x l
    (idx n p (l*n+k) a) (idx n q (l*n+m) b)
  have fin (a b) : Function.HasFiniteSupport (F a b) := Native.left_fin _ _ tr _ _ _ _ _ _
  change P.flip x (∑ᶠ i, _) = sign p q l * ∑ a ∈ range D, ∑ b ∈ range D, P f (∑ᶠ i, F a b i)
  rw [map_finsum _ (Native.left_fin (n := n) Z Z tz u v f l k m)]
  simp_rw [← map_sum]
  have t (a) := sum_finsum_comm (range D) (F a) (fun b _ => fin a b)
  have s (a) := Function.HasFiniteSupport.sum (fin a) (range D)
  simp_rw [t]
  rw [sum_finsum_comm (range D) (fun a i => ∑ b ∈ range D, F a b i) (fun a _ => s a)]
  let L := sign p q l • P f
  change _ = L (∑ᶠ i, ∑ a ∈ range D, ∑ b ∈ range D, F a b i)
  rw [map_finsum _ (Function.HasFiniteSupport.sum s (range D))]
  refine finsum_congr fun i => ?_
  simp only [L,LinearMap.smul_apply,map_sum,smul_eq_mul]
  simp only [← mul_sum]
  exact left_term adj hu hv x f l k m i D dp dq

#print axioms left_change
end MonsterRoute.Opposite
end
