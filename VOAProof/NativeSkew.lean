import NativeJacobi
import VOA.Moonshine.LatticeTwistedScalar
import VOA.Moonshine.HeisenbergTwistedModuleFieldComm

/-! Reverse the iterate in the twisted Jacobi identity using
only translation of individual fields and skew symmetry on the line. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open MonsterRoute.Fractional.Column (Trunc)
open VOA VOA.VertexOperatorAlgebra Module TwistedReduction
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ)
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N)

def Deriv : Prop := ∀ u (k : ℤ) x, Y (V.toPreVertexAlgebra.T u) k x =
    (-(k:ℂ)/n) • Y u (k-n) x

variable {n} [NeZero n]

theorem power_rule (deriv : Deriv n V Y) (u : A) (k : ℤ) (x : M) (j : ℕ) :
    (j.factorial:ℂ)⁻¹ • Y ((V.toPreVertexAlgebra.T^j) u) k x =
      ((-1:ℂ)^j * cbinom ((k:ℂ)/n) j) • Y u (k-j*n) x := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  induction j generalizing k with
  | zero => simp [cbinom]
  | succ j ih =>
    rw [pow_succ',End.mul_apply,deriv,Nat.factorial_succ,Nat.cast_mul,mul_inv,mul_smul,
      smul_comm (j.factorial:ℂ)⁻¹,ih,show k-n-j*n = k-(j.succ:ℤ)*n by push_cast; ring,
      show ((↑(k-n:ℤ):ℂ)/n) = (k:ℂ)/n-1 by push_cast; rw [sub_div,div_self nn]]
    simp only [smul_smul,Nat.cast_add,Nat.cast_one,pow_succ]
    congr 1
    have e := cbinom_succ_mul ((k:ℂ)/n) j
    have nz : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [(eq_div_iff nz).mpr e]
    ring

open Column.Boundary (sign convolution)

theorem turn_term (deriv : Deriv n V Y) (u v : A) (x : M) (l k m : ℤ) (i j : ℕ) :
    cbinom ((k:ℂ)/n) i •
      Y ((j.factorial : ℂ)⁻¹ • sgn (-(l+i)-1-j) •
        ((V.toPreVertexAlgebra.T ^ j) ((V.Y v) (-(l+i)-1-j) u))) (k+m-i*n) x =
      (-negOnePow l * ((-1:ℂ)^i * cbinom ((k:ℂ)/n) i *
        cbinom ((k:ℂ)/n + (m:ℂ)/n - i) j)) •
          Y (V.smul v (l+((i+j:ℕ):ℤ)) u) (m+k-((i+j:ℕ):ℤ)*n) x := by
  have t : (V.Y v) (-(l+i)-1-j) u = V.smul v (l+((i+j:ℕ):ℤ)) u := by
    change _ = (V.Y v) (-(l+((i+j:ℕ):ℤ))-1) u
    rw [show -(l+i)-1-j = -(l+((i+j:ℕ):ℤ))-1 by omega]
  simp only [t,map_smul,Pi.smul_apply,LinearMap.smul_apply]
  rw [smul_comm _ (sgn _),power_rule V Y deriv,
    show ((↑(k+m-i*n:ℤ):ℂ)/n) = (k:ℂ)/n + (m:ℂ)/n - i by
      push_cast
      rw [sub_div,add_div,mul_div_cancel_right₀ _ (by exact_mod_cast (NeZero.ne n))],
    show k+m-i*n-j*n = m+k-((i+j:ℕ):ℤ)*n by push_cast; ring]
  simp only [smul_smul]
  congr 1
  linear_combination cbinom ((k:ℂ)/n) i * cbinom ((k:ℂ)/n + (m:ℂ)/n - i) j * sign l i j

theorem reverse_sum (deriv : Deriv n V Y) (u v : A) (x : M) (l k m : ℤ) (d : ℕ)
    (cut : ∀ s : ℕ, d ≤ s → V.smul v (l+s) u = 0) :
    (∑ i ∈ Finset.range d, right n V Y u v x l k m i) =
      -negOnePow l • ∑ i ∈ Finset.range d, right n V Y v u x l m k i := by
  let F := fun (i j : ℕ) =>
    (-negOnePow l * ((-1:ℂ)^i * cbinom ((k:ℂ)/n) i *
        cbinom ((k:ℂ)/n + (m:ℂ)/n - i) j)) •
          Y (V.smul v (l+((i+j:ℕ):ℤ)) u) (m+k-((i+j:ℕ):ℤ)*n) x
  have e (i : ℕ) : right n V Y u v x l k m i = ∑ j ∈ Finset.range d, F i j := by
    rw [right,V.skew_mode,finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
    · simp only [map_sum,Finset.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl (fun j _ => turn_term V Y deriv u v x l k m i j)
    intro j hj
    by_contra no
    have z : (V.Y v) (-(l+i)-1-j) u = 0 := by
      rw [show -(l+i)-1-j = -(l+((i+j:ℕ):ℤ))-1 by omega]
      exact cut (i+j) (by simp at no;omega)
    exact hj (by simp only [z,map_zero,smul_zero])
  simp_rw [e]
  rw [sum_range_sq_eq_sum_antidiagonal d F (fun i j h => by simp only [F,cut _ h,map_zero,LinearMap.zero_apply,Pi.zero_apply,smul_zero]),Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold right
  rw [← convolution ((k:ℂ)/n),Finset.sum_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold F
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp,mul_smul]
#print axioms reverse_sum
end MonsterRoute.Fractional.Native
