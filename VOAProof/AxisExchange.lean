import PeriodSum
import Mathlib.NumberTheory.ZetaValues

/-! The zero translate is the Fourier series of a Bernoulli
polynomial. We use the same normalization on both axes. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

open Complex

def normal (m : ℕ) := ((m:ℂ)+1)/(2*π*I)^(m+2)

def bern (m : ℕ) (x : ℂ) :=
  ((Polynomial.bernoulli m).map (algebraMap ℚ ℂ)).eval x

theorem cast_bern (m : ℕ) (x : ℝ) : (bernoulliFun m x : ℂ) = bern m x := by
  unfold bernoulliFun bern
  have h := Polynomial.eval_map_apply (p := (Polynomial.bernoulli m).map (algebraMap ℚ ℝ))
    (f := Complex.ofRealHom) x
  rw [Polynomial.map_map,show Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ from
    Subsingleton.elim _ _] at h
  exact h.symm

theorem axis (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    normal m * line (m+2) (exp (2*π*I*x)) 0 =
      -(bern (m+2) x / (((m:ℂ)+2)*m.factorial)) := by
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := m+2) (by omega) hx
  have t : line (m+2) (exp (2*π*I*x)) 0 =
      -(2*π*I)^(m+2)/((m+2).factorial:ℂ) * (bernoulliFun (m+2) x:ℂ) := by
    refine Eq.trans (tsum_congr (fun b => ?_)) h.tsum_eq
    rw [fourier_coe_apply,Complex.ofReal_one,div_one,zero_add,← Complex.exp_int_mul,mul_comm _ (1/_)]
    congr 2
    ring
  rw [t,cast_bern,normal,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  field_simp
  ring

theorem normal_factor (m : ℕ) :
    normal m * factor (m+1) = (-1:ℂ)^m / m.factorial := by
  unfold normal factor
  rw [show (-2:ℂ)*π*I = -1*(2*π*I) by ring,mul_pow (-1:ℂ),show m+1+1=m+2 by rfl,pow_add (-1:ℂ) m 2,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  field_simp

#print axioms axis
#print axioms normal_factor
end MonsterRoute.Heat.Periods
end

/-! Fourier expansion on the imaginary axis, with a possible
fractional shift in the frequencies. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

def point (x : ℝ) : ℂ := Complex.I / (2*π) * x

def upper (x : ℝ) (hx : 0 < x) : ℍ := ⟨point x,by
  rw [point,div_mul_eq_mul_div,show (2*(π:ℂ)) = ((2*π:ℝ):ℂ) by push_cast; rfl,
    Complex.div_ofReal_im]
  simp
  positivity⟩

def multiple {x : ℝ} (hx : 0 < x) (l : ℕ) : ℍ :=
  ⟨((l:ℂ)+1) * point x,by
    have h : 0 < (point x).im := (upper x hx).im_pos
    simp only [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.natCast_re,
      Complex.natCast_im,Complex.one_re,Complex.one_im,zero_mul,add_zero]
    positivity⟩

def wave (b : ℝ) (m : ℕ) (x : ℝ) (l : ℕ) : ℂ :=
  ∑' n : ℕ, Complex.ofReal (((n:ℝ)+b)^(m+1) * Real.exp (-(((n:ℝ)+b)*x*((l:ℝ)+1))))

theorem fourier_axis {N : ℕ} [NeZero N] (r : Fin N) (m : ℕ) {x : ℝ} (hx : 0 < x) (l : ℕ) :
    line (m+2) (unity N ^ r.val)⁻¹ (((l:ℂ)+1) * point x) =
      factor (m+1) * wave ((r.val:ℝ)/N) m x l := by
  refine (phase_lipschitz (k := m+1) (by omega) (multiple hx l) r).trans ?_
  unfold wave
  congr 1
  apply tsum_congr
  intro n
  unfold termAt
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  congr 2
  change 2*(π:ℂ)*Complex.I*(((l:ℂ)+1)*point x)*_ = _
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold point
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem neg_value (k : ℕ) (a : ℂ) (x : ℝ) (l : ℕ) :
    line k a (((-((l:ℤ)+1):ℤ):ℂ)*point x) =
      (-1:ℂ)^k * line k a⁻¹ (((l:ℂ)+1)*point x) := by
  push_cast
  rw [neg_mul,minus_line]

theorem exponent {N : ℕ} (r : Fin N) :
    unity N ^ r.val = Complex.exp (2*π*Complex.I*((r.val:ℝ)/N:ℝ)) := by
  rw [unity,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem opposite {N : ℕ} (r : Fin N) :
    (unity N ^ (N-r.val))⁻¹ = unity N ^ r.val := by
  have : NeZero N := ⟨r.pos.ne'⟩
  have h : unity N ^ (N-r.val) * unity N ^ r.val = 1 := by
    rw [← pow_add,Nat.sub_add_cancel r.isLt.le,primitive.pow_eq_one]
  exact inv_eq_of_mul_eq_one_right h

#print axioms fourier_axis
end MonsterRoute.Heat.Periods
end

/-! The change of periods for the Fourier coefficients, including
weight two in every nontrivial phase. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

def constantTerm (m : ℕ) (b : ℝ) :=
  -(bern (m+2) b / (((m:ℂ)+2)*m.factorial))

def total (m : ℕ) (b : ℝ) (A B : ℂ) :=
  constantTerm m b + (((-1:ℂ)^m)*A+B)/m.factorial

def phase (N r : ℕ) := unity N ^ r

def back {N : ℕ} (r : Fin N) : ℝ := if r.val = 0 then 0 else 1-(r.val:ℝ)/N

theorem unshifted (m : ℕ) {x : ℝ} (hx : 0 < x) (l : ℕ) :
    line (m+2) 1 (((l:ℂ)+1)*point x) = factor (m+1)*wave 0 m x l := by
  simpa using fourier_axis (0 : Fin 1) m hx l

theorem other_side {N : ℕ} [NeZero N] (r : Fin N) (m : ℕ) {x : ℝ} (hx : 0 < x) (l : ℕ) :
    line (m+2) (phase N r.val) (((l:ℂ)+1)*point x) = factor (m+1)*wave (back r) m x l := by
  by_cases h : r.val = 0
  · simp [phase,back,h,unshifted m hx]
  have p : (N:ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have t := fourier_axis (⟨N-r.val,by omega⟩ : Fin N) m hx l
  change line _ (unity N ^ (N-r.val))⁻¹ _ = _ at t
  rw [opposite r] at t
  have e : ((N-r.val:ℕ):ℝ)/N = back r := by
    rw [Nat.cast_sub r.isLt.le,sub_div,div_self p,back,ite_eq_right h]
  exact t.trans (congrArg (fun b => factor (m+1)*wave b m x l) e)

theorem normalize {m : ℕ} {b : ℝ} {A B : ℂ} {f : ℤ → ℂ}
    (pos : HasSum (fun n : ℕ => f (n+1)) (factor (m+1)*A))
    (zero : normal m * f 0 = constantTerm m b)
    (neg : HasSum (fun n : ℕ => f (-(n+1))) (((-1:ℂ)^(m+2)*factor (m+1))*B)) :
    Summable f ∧ normal m * (∑' n, f n) = total m b A B := by
  have h := HasSum.of_add_one_of_neg_add_one (f := f) pos neg
  refine ⟨h.summable,?_⟩
  rw [h.tsum_eq,mul_add,mul_add,zero,← mul_assoc,normal_factor,total,
    ← mul_assoc,← mul_assoc,mul_comm (normal m),mul_assoc _ (normal m),normal_factor,
    pow_add (-1:ℂ) m 2,show (-1:ℂ)^2 = 1 by norm_num,mul_one]
  have e : ((-1:ℂ)^m)^2 = 1 := by rw [pow_right_comm]; norm_num
  linear_combination (B/(m.factorial:ℂ)) * e

theorem hot_sum (m : ℕ) {x : ℝ} (hx : 0 < x) {a A B : ℂ}
    (pos : HasSum (fun n : ℕ => a^(n+1) * wave 0 m x n) A)
    (neg : HasSum (fun n : ℕ => a⁻¹^(n+1) * wave 0 m x n) B) :
    let f := fun n : ℤ => a^n * line (m+2) 1 (n*point x)
    Summable f ∧ normal m * (∑' n, f n) = total m 0 A B := by
  apply normalize
  · refine (pos.mul_left _).congr_fun ?_
    intro n
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,unshifted m hx,
      show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega,zpow_natCast,mul_left_comm]
  · simpa [constantTerm] using axis m (x := 0) (by simp)
  · refine (neg.mul_left _).congr_fun ?_
    intro n
    rw [neg_value,inv_one,unshifted m hx,zpow_neg,show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by omega,
      zpow_natCast,inv_pow]
    ring

theorem cold_sum {N : ℕ} [NeZero N] (r : Fin N) (m : ℕ) {x : ℝ} (hx : 0 < x)
    {A B : ℂ} (pos : HasSum (wave (back r) m x) A) (neg : HasSum (wave ((r.val:ℝ)/N) m x) B) :
    let f := fun n : ℤ => line (m+2) (phase N r.val) (n*point x)
    Summable f ∧ normal m * (∑' n, f n) = total m ((r.val:ℝ)/N) A B := by
  apply normalize
  · refine (pos.mul_left _).congr_fun ?_
    intro n
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,other_side r m hx]
  · rw [Int.cast_zero,zero_mul,phase,exponent]
    apply axis
    exact ⟨by positivity,(div_le_one (by exact_mod_cast r.pos)).mpr (by exact_mod_cast r.isLt.le)⟩
  · refine (neg.mul_left _).congr_fun ?_
    intro n
    rw [neg_value,phase,fourier_axis r m hx,mul_assoc]

theorem axis_exchange {N : ℕ} [NeZero N] (r : Fin N) (m : ℕ) (ok : 0 < r.val ∨ 0 < m)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (inv : point x * point y = -1)
    {A B C D : ℂ}
    (a : HasSum (fun n : ℕ => phase N r.val ^ (n+1) * wave 0 m x n) A)
    (b : HasSum (fun n : ℕ => (phase N r.val)⁻¹ ^ (n+1) * wave 0 m x n) B)
    (c : HasSum (wave (back r) m y) C) (d : HasSum (wave ((r.val:ℝ)/N) m y) D) :
    point x ^ (m+2) * total m 0 A B = total m ((r.val:ℝ)/N) C D := by
  obtain ⟨h,t⟩ := hot_sum m hx a b
  have unit : ‖phase N r.val‖ = 1 := by
    rw [phase,norm_pow,primitive.norm'_eq_one (NeZero.ne N),one_pow]
  have ne : phase N r.val ≠ 1 ∨ 3 ≤ m+2 := by
    rcases ok with p|p
    · exact Or.inl (fun e => (Nat.not_dvd_of_pos_of_lt p r.isLt)
        ((primitive.pow_eq_one_iff_dvd _).mp e))
    exact Or.inr (by omega)
  rw [← t,← (cold_sum r m hy c d).2,mul_left_comm]
  exact congrArg (fun u => normal m*u) (exchange (by omega : 2 ≤ m+2)
    (upper x hx) (upper y hy) inv unit ne h)

#print axioms axis_exchange
end MonsterRoute.Heat.Periods
end
