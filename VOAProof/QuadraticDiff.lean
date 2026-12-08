import PolynomialMoments

/-! Contract the Hessian of a polynomial with a symmetric matrix.
Applying the resulting operator to powers of a linear form reads
off powers of the associated quadratic form. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {J : Type} [Fintype J] [DecidableEq J]

def lin (x : J → ℂ) : MvPolynomial J ℂ := ∑ i, C (x i) * X i
def row (A : Matrix J J ℂ) (i : J) := lin (A i)
def q (A : Matrix J J ℂ) : MvPolynomial J ℂ := ∑ i, X i * row A i
def val (A : Matrix J J ℂ) (x : J → ℂ) := ∑ i, ∑ j, A i j * x i * x j
def lap (A : Matrix J J ℂ) (f : MvPolynomial J ℂ) : MvPolynomial J ℂ := ∑ i, ∑ j, C (A i j) * pderiv i (pderiv j f)
def cross (A : Matrix J J ℂ) (f h : MvPolynomial J ℂ) : MvPolynomial J ℂ := ∑ i, ∑ j, C (A i j) * pderiv i f * pderiv j h

variable (A B : Matrix J J ℂ) (f h : MvPolynomial J ℂ)

theorem dlin (x : J → ℂ) (i : J) : pderiv i (lin x) = C (x i) := by
  simp [lin,map_sum,pderiv_X,Pi.single_apply,mul_ite]

theorem drow (i j) : pderiv i (row A j) = C (A j i) := dlin (A j) i

theorem dq (s : Aᵀ = A) (i) : pderiv i (q A) = 2 * row A i := by
  have t (j) : A j i = A i j := congrArg (fun M => M i j) s
  simp only [q,map_sum,pderiv_mul,drow,t,pderiv_X,Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  · simp [Pi.single_apply,ite_mul]
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq J] in
theorem lap_add : lap A (f+h) = lap A f + lap A h := by
  simp only [lap,map_add,mul_add,Finset.sum_add_distrib]

omit [DecidableEq J] in
theorem lap_sum {I : Type} (S : Finset I) (F : I → MvPolynomial J ℂ) :
    lap A (∑ i ∈ S, F i) = ∑ i ∈ S, lap A (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lap]
  | @insert i S hi ih => rw [Finset.sum_insert hi,lap_add,ih,Finset.sum_insert hi]

omit [DecidableEq J] in
theorem lap_const (c : ℂ) : lap A (C c * f) = C c * lap A f := by
  simp only [lap,pderiv_mul,pderiv_C,zero_mul,zero_add,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem lap_nat (n : ℕ) : lap A ((n : MvPolynomial J ℂ) * f) = n * lap A f := by
  simpa using lap_const A f n

omit [DecidableEq J] in
theorem lap_num (n : ℕ) [n.AtLeastTwo] : lap A (OfNat.ofNat n * f) = OfNat.ofNat n * lap A f := by
  simpa only [Nat.cast_ofNat] using lap_nat A f (OfNat.ofNat n)

omit [DecidableEq J] in
theorem cross_comm (s : Aᵀ = A) : cross A f h = cross A h f := by
  unfold cross
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from congrArg (fun M => M i j) s]
  ring

omit [DecidableEq J] in
theorem lap_mul (s : Aᵀ = A) :
    lap A (f*h) = lap A f * h + f * lap A h + 2 * cross A f h := by
  rw [two_mul] -- split the two mixed terms below
  conv_rhs => rhs; lhs; rw [cross_comm A f h s]
  unfold lap cross
  simp only [pderiv_mul,map_add,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end MonsterRoute.Canonical.Quartic
