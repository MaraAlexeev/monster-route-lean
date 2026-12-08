import QuadraticDiff

/-! Two contraction identities reduce all differentiated terms to
traces and quadratic forms of powers of one matrix. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {J : Type} [Fintype J] [DecidableEq J]

variable (A B D : Matrix J J ℂ)
omit [DecidableEq J] in
theorem row_mul (i) : row (A*B) i = ∑ j, C (A i j) * row B j := by
  simp only [row,lin,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq J] in
theorem sandwich (s : Bᵀ = B) :
    q (B*(A*D)) = ∑ i, ∑ j, C (A i j) * row B i * row D j := by
  have t (i j) : B j i = B i j := congrArg (fun M => M i j) s
  unfold q
  simp_rw [row_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have br : row B i = ∑ k, C (B i k) * X k := rfl
  simp only [br,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [t i k]; ring

theorem cross_q (b : Bᵀ = B) (d : Dᵀ = D) :
    cross A (q B) (q D) = 4 * q (B*(A*D)) := by
  rw [sandwich A B D b]
  simp only [cross,dq B b,dq D d,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lap_q (b : Bᵀ = B) : lap A (q B) = 2 * C (A*B).trace := by
  simp only [lap,dq B b,pderiv_mul,drow,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    map_sum,map_mul,Finset.mul_sum]
  have z (i : J) : pderiv i (2 : MvPolynomial J ℂ) = 0 := by
    rw [show (2 : MvPolynomial J ℂ) = C 2 from (map_ofNat C 2).symm,pderiv_C]
  simp only [z,zero_mul,zero_add]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem cross_mul (f g h : MvPolynomial J ℂ) :
    cross A (f*g) h = f * cross A g h + g * cross A f h := by
  simp only [cross,pderiv_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lap_lin (x : J → ℂ) (n : ℕ) :
    lap A (lin x ^ (n+2)) =
    C (((n:ℂ)+2)*((n:ℂ)+1)*val A x) * lin x ^ n := by
  have z (i : J) (m : ℕ) : pderiv i (m : MvPolynomial J ℂ) = 0 := by simp
  simp only [lap,pderiv_pow,pderiv_mul,dlin,z,pderiv_C,zero_mul,mul_zero,zero_add,add_zero,
    show n+2-1=n+1 by omega,show n+1-1=n by omega]
  simp only [val,Finset.mul_sum,map_sum,map_mul,Finset.sum_mul,map_add,map_natCast,map_ofNat,map_one]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

#print axioms lap_lin
#print axioms cross_q
end MonsterRoute.Canonical.Quartic
