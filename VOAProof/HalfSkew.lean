import HalfJacobi
import VOA.Moonshine.LatticeTwistedScalar
import VOA.Moonshine.HeisenbergTwistedModuleFieldComm

/-! Reverse the iterate in the half-twisted Jacobi identity using
only translation of individual fields and skew symmetry on the line. -/
noncomputable section
namespace MonsterRoute.Fractional.Column.Boundary
open VOA VOA.VertexOperatorAlgebra Module TwistedReduction
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)

def Deriv : Prop := ∀ u (k : ℤ) x, Y (V.toPreVertexAlgebra.T u) k x =
    (-(k:ℂ)/2) • Y u (k-2) x

theorem power_rule (deriv : Deriv V Y) (u : A) (k : ℤ) (x : M) (j : ℕ) :
    (j.factorial:ℂ)⁻¹ • Y ((V.toPreVertexAlgebra.T^j) u) k x =
      ((-1:ℂ)^j * cbinom ((k:ℂ)/2) j) • Y u (k-j*2) x := by
  induction j generalizing k with
  | zero => simp [cbinom]
  | succ j ih =>
    rw [pow_succ',End.mul_apply,deriv,Nat.factorial_succ,Nat.cast_mul,mul_inv,mul_smul,
      smul_comm (j.factorial:ℂ)⁻¹,ih,show k-2-j*2 = k-(j.succ:ℤ)*2 by omega,
      show ((↑(k-2:ℤ):ℂ)/2) = (k:ℂ)/2-1 by push_cast; ring]
    simp only [smul_smul,Nat.cast_add,Nat.cast_one,pow_succ]
    congr 1
    have e := cbinom_succ_mul ((k:ℂ)/2) j
    have nz : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [(eq_div_iff nz).mpr e]
    ring

theorem reflect (a : ℂ) (j : ℕ) :
    cbinom a j = (-1:ℂ)^j * cbinom (-a+j-1) j := by
  simpa only [neg_neg] using VOA.Moonshine.LatticeTwisted.cbinom_neg (-a) j

theorem convolution (a b : ℂ) (s : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (-1:ℂ)^p.1 * cbinom a p.1 *
      cbinom (a+b-p.1) p.2) = cbinom b s := by
  conv_rhs => rw [reflect,show -b+s-1 = a + (-a-b+s-1) by ring,cbinom_add,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have l := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have e : (p.1:ℂ)+p.2 = s := by exact_mod_cast l
  rw [reflect (a+b-p.1),show -(a+b-p.1)+p.2-1 = -a-b+s-1 by rw [← e]; ring,
      ← l,pow_add]
  ring

theorem sign (l : ℤ) (i j : ℕ) :
    sgn (-(l+i)-1-j) * (-1:ℂ)^j = -negOnePow l * (-1:ℂ)^i := by
  change negOnePow _ * _ = _
  rw [show -(l+i)-1-j = -(l+i+j)-1 by ring,negOnePow_pred,
    show negOnePow (-(l+i+j)) = negOnePow (l+i+j) by simp only [negOnePow,even_neg],
    negOnePow_add,negOnePow_add,negOnePow_natCast,negOnePow_natCast]
  have e : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_pow];simp
  linear_combination -negOnePow l * (-1:ℂ)^i * e

theorem turn_term (deriv : Deriv V Y) (u v : A) (x : M) (l k m : ℤ) (i j : ℕ) :
    cbinom ((k:ℂ)/2) i •
      Y ((j.factorial : ℂ)⁻¹ • sgn (-(l+i)-1-j) •
        ((V.toPreVertexAlgebra.T ^ j) ((V.Y v) (-(l+i)-1-j) u))) (k+m-i*2) x =
      (-negOnePow l * ((-1:ℂ)^i * cbinom ((k:ℂ)/2) i *
        cbinom ((k:ℂ)/2 + (m:ℂ)/2 - i) j)) •
          Y (V.smul v (l+((i+j:ℕ):ℤ)) u) (m+k-((i+j:ℕ):ℤ)*2) x := by
  have t : (V.Y v) (-(l+i)-1-j) u = V.smul v (l+((i+j:ℕ):ℤ)) u := by
    change _ = (V.Y v) (-(l+((i+j:ℕ):ℤ))-1) u
    rw [show -(l+i)-1-j = -(l+((i+j:ℕ):ℤ))-1 by omega]
  simp only [t,map_smul,Pi.smul_apply,LinearMap.smul_apply]
  rw [smul_comm _ (sgn _),power_rule V Y deriv,
    show ((↑(k+m-i*2:ℤ):ℂ)/2) = (k:ℂ)/2 + (m:ℂ)/2 - i by push_cast; ring,
    show k+m-i*2-j*2 = m+k-((i+j:ℕ):ℤ)*2 by omega]
  simp only [smul_smul]
  congr 1
  linear_combination cbinom ((k:ℂ)/2) i * cbinom ((k:ℂ)/2 + (m:ℂ)/2 - i) j * sign l i j

theorem reverse_sum (deriv : Deriv V Y) (u v : A) (x : M) (l k m : ℤ) (d : ℕ)
    (cut : ∀ s : ℕ, d ≤ s → V.smul v (l+s) u = 0) :
    (∑ i ∈ Finset.range d, right V Y u v x l k m i) =
      -negOnePow l • ∑ i ∈ Finset.range d, right V Y v u x l m k i := by
  let F := fun (i j : ℕ) =>
    (-negOnePow l * ((-1:ℂ)^i * cbinom ((k:ℂ)/2) i *
        cbinom ((k:ℂ)/2 + (m:ℂ)/2 - i) j)) •
          Y (V.smul v (l+((i+j:ℕ):ℤ)) u) (m+k-((i+j:ℕ):ℤ)*2) x
  have e (i : ℕ) : right V Y u v x l k m i = ∑ j ∈ Finset.range d, F i j := by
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
  rw [← convolution ((k:ℂ)/2),Finset.sum_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold F
  rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp,mul_smul]
#print axioms reverse_sum
end MonsterRoute.Fractional.Column.Boundary
