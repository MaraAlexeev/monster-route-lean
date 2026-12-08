import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A two-temperature modular bootstrap argument. If a positive character
with vacuum exponent -1/3 or -2/3 is invariant under t ↦ 1/t, the first
excited coefficient cannot vanish. Only four evaluations are used. -/
noncomputable section
namespace MonsterRoute.Thermal
open Real
set_option maxHeartbeats 1600000

def q := Real.exp (Real.pi / 90)
def lo : ℝ := 103551/100000
def hi : ℝ := 103554/100000

theorem bounds : lo ≤ q ∧ q ≤ hi := by
  have a : 0 ≤ (3.1415:ℝ)/90 := by norm_num
  have b : 0 ≤ (3.1416:ℝ)/90 := by norm_num
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right pi_gt_d4.le (by norm_num : (0:ℝ) ≤ 90)))
    have t := Real.exp_bound (x := (3.1415:ℝ)/90) (by norm_num) (n := 4) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    unfold lo
    linarith [(abs_le.mp t).1]
  · apply le_trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right pi_lt_d4.le (by norm_num : (0:ℝ) ≤ 90)))
    apply (Real.exp_bound' b (by norm_num) (n := 4) (by decide)).trans
    norm_num [Finset.sum_range_succ,Nat.factorial,hi]

theorem qone : 1 ≤ q := le_trans (by norm_num [lo] : 1 ≤ lo) bounds.1
theorem lower (n : ℕ) : lo^n ≤ q^n := pow_le_pow_left₀ (by norm_num [lo]) bounds.1 n
theorem upper (n : ℕ) : q^n ≤ hi^n := pow_le_pow_left₀ (zero_le_one.trans qone) bounds.2 n

theorem vacuum (k : ℕ) (hk : k = 1 ∨ k = 2) :
    0 < (q^(45*k) - q^(80*k)) - 41/20 * (q^(50*k) - q^(72*k)) := by
  have t : 0 < (lo^(45*k) - hi^(80*k)) - 41/20 * (hi^(50*k) - lo^(72*k)) := by
    rcases hk with rfl | rfl <;> norm_num [lo,hi]
  linarith only [t,lower (45*k),upper (80*k),upper (50*k),lower (72*k)]

theorem excited (m : ℕ) (hm : 4 ≤ m) :
    0 < q^(35*m) - 1 - 41/20 * (q^(30*m) - q^(8*m)) := by
  rcases eq_or_lt_of_le hm with eq | lt
  · subst m
    have t : 0 < lo^(35*4) - 1 - 41/20 * (hi^(30*4) - lo^(8*4)) := by norm_num [lo,hi]
    exact t.trans_le (sub_le_sub (sub_le_sub (lower _) le_rfl)
      (mul_le_mul_of_nonneg_left (sub_le_sub (upper _) (lower _)) (by norm_num)))
  · have f : 41/20 ≤ q^(5*m) := le_trans
      (le_trans (by norm_num [lo] : (41:ℝ)/20 ≤ lo^25) (lower 25))
      (pow_le_pow_right₀ qone (by omega))
    have t := mul_le_mul_of_nonneg_right f (pow_nonneg (zero_le_one.trans qone) (30*m))
    rw [← pow_add,show 5*m + 30*m = 35*m by omega] at t
    linarith only [t,one_le_pow₀ (n := 8*m) qone]

def term (k n : ℕ) (t : ℝ) := Real.exp (2 * Real.pi * t * ((k:ℝ)/3 - n))

theorem positive (k n : ℕ) (hk : k = 1 ∨ k = 2) (hn : n ≠ 1) :
    0 < (term k n (3/4) - term k n (4/3)) -
      41/20 * (term k n (5/6) - term k n (6/5)) := by
  have power (j m : ℕ) : q^(j*m) = Real.exp ((j:ℝ)*m*(Real.pi/90)) := by
    rw [q,← Real.exp_nat_mul,Nat.cast_mul]
  by_cases z : n = 0
  · subst n
    have t := vacuum k hk
    rw [power,power,power,power] at t
    unfold term
    push_cast at *
    convert t using 1; ring_nf
  · let m := 3*n-k
    have hm : 4 ≤ m := by unfold m; omega
    have e : (m:ℝ) = 3*n-(k:ℝ) := by
      exact_mod_cast (show (m:ℤ) = 3*(n:ℤ)-k by unfold m; omega)
    let c := Real.exp (80*m*(Real.pi/90))
    have scale (j : ℕ) (t : ℝ) (ht : 80-60*t = j) : term k n t * c = q^(j*m) := by
      unfold c; rw [power,term,← Real.exp_add]
      congr 1
      rw [e,← ht]
      ring
    apply pos_of_mul_pos_left _ (Real.exp_pos (80*m*(Real.pi/90))).le
    change 0 < (_ - _ * _) * c
    rw [sub_mul,mul_assoc,sub_mul,sub_mul,scale 35 _ (by norm_num),scale 0 _ (by norm_num),
      scale 30 _ (by norm_num),scale 8 _ (by norm_num),zero_mul,pow_zero]
    exact excited m hm

def series (a : ℕ → ℕ) (k : ℕ) (t : ℝ) := ∑' n, (a n : ℝ) * term k n t

theorem first_positive (a : ℕ → ℕ) (k : ℕ) (hk : k = 1 ∨ k = 2) (vac : 0 < a 0)
    (summ : ∀ t : ℝ, 0 < t → Summable (fun n => (a n : ℝ) * term k n t))
    (inv : ∀ t : ℝ, 0 < t → series a k t⁻¹ = series a k t) : 0 < a 1 := by
  by_contra! bad
  have z : a 1 = 0 := by omega
  let f (t : ℝ) (n : ℕ) := (a n : ℝ) * term k n t
  let g (n : ℕ) := (f (3/4) n - f (4/3) n) - 41/20 * (f (5/6) n - f (6/5) n)
  have total : HasSum g 0 := by
    have h (t : ℝ) (ht : 0 < t) : HasSum (f t) (series a k t) := (summ t ht).hasSum
    have s := ((h (3/4) (by norm_num)).sub (h (4/3) (by norm_num))).sub
      (((h (5/6) (by norm_num)).sub (h (6/5) (by norm_num))).mul_left (41/20))
    rw [← inv (4/3) (by norm_num),← inv (6/5) (by norm_num)] at s
    norm_num at s
    exact s
  have eq (n) : g n = (a n : ℝ) * ((term k n (3/4) - term k n (4/3)) -
      41/20 * (term k n (5/6) - term k n (6/5))) := by unfold g f; ring
  have nn (n) : 0 ≤ g n := by
    rw [eq]
    by_cases h : n = 1
    · simp [h,z]
    · exact mul_nonneg (by positivity) (positive k n hk h).le
  have p : 0 < g 0 := by
    rw [eq]
    exact mul_pos (by exact_mod_cast vac) (positive k 0 hk (by decide))
  exact (not_lt_of_ge (total.summable.le_tsum 0 (fun i _ => nn i) |>.trans total.tsum_eq.le)) p

#print axioms first_positive
end MonsterRoute.Thermal
