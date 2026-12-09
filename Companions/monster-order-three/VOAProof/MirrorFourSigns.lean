import MirrorFiniteTests

/-! To check the trace convention for a proposed pair of abelian
cocycles, only the primitive base axes, their mutual exchange, and the
primitive lattice charge need to be examined. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open Canonical.Subdivision Gluing
set_option maxHeartbeats 1300000
variable {G : Type} [AddCommGroup G] (P : Cocycle G Phase)

def double (x y : G) := P.O x y + P.O y x

theorem double_add (x y z : G) : double P x (y+z) = double P x y + double P x z := by
  unfold double
  rw [P.right,P.left]
  abel

theorem double_zsmul (x y : G) (k : ℤ) : double P x (k • y) = k • double P x y := by
  let b : G →+ Phase := AddMonoidHom.mk' (double P x) (double_add P x)
  exact b.map_zsmul k y

theorem double_both (x y : G) (j k : ℤ) :
    double P (j • x) (k • y) = (j*k) • double P x y := by
  have sym (a b : G) : double P a b = double P b a := add_comm _ _
  rw [sym,double_zsmul,sym _ x,double_zsmul,mul_smul]

theorem diagonal_zsmul (x : G) (k : ℤ) : P.O (k • x) (k • x) = (k*k) • P.O x x := by
  let q (m : ℤ) := P.O (m • x) (m • x) - (m*m) • P.O x x
  have step (m : ℤ) : q (m+1) = q m := by
    have h : P.O (m • x) x + P.O x (m • x) = m • (P.O x x + P.O x x) := by
      rw [add_comm]
      exact double_zsmul P x x m
    dsimp only [q]
    rw [add_smul,one_smul,Phases.polar,h,show (m+1)*(m+1)=m*m+m+m+1 by ring]
    module
  suffices h : q k = 0 from sub_eq_zero.mp h
  induction k using Int.induction_on with
  | zero => simp [q,P.unit]
  | succ i h => exact (step _).trans h
  | pred i h => rw [← step,sub_add_cancel];exact h

theorem scalar_multiple {a : Phase} {z : ℂ} (h : scalar (-a) = Complex.exp z) (k : ℤ) :
    scalar (k • a) = Complex.exp (-(k:ℂ)*z) := by
  have f : ∀ b : Phase, scalar (-b) = (scalar b)⁻¹ := by
    intro b
    change (b.toMul⁻¹).val = _
    simp [scalar]
  have t : scalar a = Complex.exp (-z) := by rw [Complex.exp_neg,← h,f,inv_inv]
  rw [neg_mul,← mul_neg,Complex.exp_int_mul,← t]
  change (a.toMul ^ k).val = a.toMul.val ^ k
  simp

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem four_signs (A : Cocycle (Label n) Phase) (B : Cocycle (ZMod (2*n)) Phase)
    (c : ℂ) (e : swapPhase A (1,0) (1,0) = 1) (f : swapPhase A (0,1) (0,1) = 1)
    (cross : swapPhase A (1,0) (0,1) * swapPhase A (0,1) (1,0) = Complex.exp (c/n))
    (root : swapPhase B 1 1 = Complex.exp (c/(4*n))) : Phases.Trace A B (-c) := by
  have axis {a : Phase} (h : scalar (-a) = 1) : a = 0 := by
    have t : -a = 0 := Units.ext h
    exact neg_eq_zero.mp t
  constructor
  · intro i j
    have m : ((i:ZMod n),(j:ZMod n)) = i • ((1,0) : Label n) + j • ((0,1) : Label n) := by
      ext <;> simp [zsmul_eq_mul]
    have h : scalar (-(double A (1,0) (0,1))) = Complex.exp (c/n) := by
      rwa [double,neg_add,scalar_add]
    rw [m,Phases.polar,diagonal_zsmul,diagonal_zsmul,axis e,axis f,smul_zero,smul_zero,
      zero_add,zero_add,← double,double_both,scalar_multiple h,Int.cast_mul]
    congr 1
    ring
  intro p
  have m : (p : ZMod (2*n)) = p • (1 : ZMod (2*n)) := by simp [zsmul_eq_mul]
  rw [m,diagonal_zsmul,scalar_multiple root,Int.cast_mul]
  congr 1
  ring

#print axioms four_signs
end MonsterRoute.Reflection.Single.Series
end
