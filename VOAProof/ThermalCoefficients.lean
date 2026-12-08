import LambertLimit
import VOA.Modularity.ZhuNormalization

/-! Two shifted sums arise from the two orders in twisted Jacobi.
At the other end of the positive imaginary axis their leading terms
forget the shift. The surviving even coefficients are exactly those
of the ordinary Zhu circle product. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA
def scale (x : ℝ) : ℂ := Complex.I / (2*Real.pi) * x

def paired (a : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^m * (lambert (1-a) (m+1) x + a * lambert (1-a) m x) +
    (lambert (1+a) (m+1) x - a * lambert (1+a) m x)

def thermal (a : ℝ) (m : ℕ) (x : ℝ) : ℂ := (paired a m x:ℂ) / m.factorial

def cusp (m : ℕ) : ℂ :=
  if m % 2 = 0 then ((m:ℂ)+1) * zhuG (m/2+1) 0 else 0

theorem paired_limit {a : ℝ} (lo : -1 < a) (hi : a < 1) (m : ℕ) :
    Tendsto (fun x => x^(m+2) * paired a m x) (𝓝[>] 0)
      (𝓝 (((-1:ℝ)^m+1) * (m+1).factorial * zsum (m+1))) := by
  have first (b : ℝ) (hb : 0 < b) := lambert_limit hb (Nat.succ_pos m) le_rfl
  have lower (b : ℝ) (hb : 0 < b) := lambert_limit hb (Nat.succ_pos m) (Nat.le_succ m)
  have hm : 0 < 1-a := by linarith
  have hp : 0 < 1+a := by linarith
  have t := (((first _ hm).add ((lower _ hm).const_mul a)).const_mul ((-1:ℝ)^m)).add
    ((first _ hp).sub ((lower _ hp).const_mul a))
  simp only [ite_true,show m ≠ m+1 by omega,ite_false,zero_mul,mul_zero,add_zero,sub_zero] at t
  rw [add_mul,one_mul,add_mul,mul_assoc ((-1:ℝ)^m)]
  refine t.congr' (Eventually.of_forall fun x => ?_)
  simp only [Nat.succ_eq_add_one,paired]
  ring

theorem zsum_even (m j : ℕ) (eq : m+2 = 2*j) :
    (zsum (m+1) : ℂ) = (-1:ℂ)^(j+1)*2^(2*j-1)*(Real.pi:ℂ)^(2*j)*
      (bernoulli (2*j):ℂ)/(2*j).factorial := by
  have h := hasSum_zeta_nat (k := j) (by omega)
  have t := h.summable.tsum_eq_zero_add
  rw [Nat.cast_zero,zero_pow (by omega : 2*j ≠ 0),one_div,inv_zero,zero_add] at t
  have e : zsum (m+1) = (-1:ℝ)^(j+1)*2^(2*j-1)*Real.pi^(2*j)*
      (bernoulli (2*j):ℝ)/(2*j).factorial := by
    rw [← h.tsum_eq,t]
    unfold zsum
    simp only [eq,Nat.cast_add,Nat.cast_one]
  rw [e]
  push_cast
  rfl

theorem constant_even (m j : ℕ) (eq : m+2 = 2*j) :
    (Complex.I / (2*Real.pi))^(m+2) * (2 * ((m+1).factorial:ℂ) * (zsum (m+1):ℂ)) /
      m.factorial = ((m:ℂ)+1) * zhuG j 0 := by
  have p : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have a : (2:ℂ)^(2*j) = 2^(2*j-1)*2 := by
    rw [← pow_succ,show 2*j-1+1 = 2*j by omega]
  have i : Complex.I^(2*j) * (-1:ℂ)^(j+1) = -1 := by
    rw [pow_mul,Complex.I_sq,pow_succ,← mul_assoc,← mul_pow]
    simp
  rw [zsum_even m j eq,zhuG_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    eq,div_pow,mul_pow,a]
  have fm : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have fj : ((2*j).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2*j)).ne'
  field_simp
  linear_combination i * (bernoulli (2*j):ℂ)

theorem thermal_limit {a : ℝ} (lo : -1 < a) (hi : a < 1) (m : ℕ) :
    Tendsto (fun x => scale x ^ (m+2) * thermal a m x) (𝓝[>] 0) (𝓝 (cusp m)) := by
  have t := (((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (paired_limit lo hi m)).const_mul ((Complex.I / (2*Real.pi))^(m+2))).div_const
      (m.factorial:ℂ))
  simp only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast] at t
  have eq : (Complex.I / (2*Real.pi))^(m+2) *
      (((-1:ℂ)^m+1)*(m+1).factorial*(zsum (m+1):ℂ)) / m.factorial = cusp m := by
    unfold cusp
    split
    · rename_i h
      have even : (-1:ℂ)^m = 1 := by
        rw [show m = 2*(m/2) by omega,pow_mul,neg_one_sq,one_pow]
      rw [even,show (1:ℂ)+1 = 2 by norm_num]
      exact constant_even _ _ (by omega)
    · rename_i h
      have odd : (-1:ℂ)^m = -1 := by
        rw [show m = 2*(m/2)+1 by omega,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul]
      rw [odd,neg_add_cancel,zero_mul,zero_mul,mul_zero,zero_div]
  rw [eq] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  simp only [scale,thermal,mul_pow]
  ring

#print axioms thermal_limit
end MonsterRoute.Heat
