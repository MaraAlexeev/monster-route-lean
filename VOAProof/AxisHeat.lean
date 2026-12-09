import ScalarCharacters
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.Tannery

/-! Positivity and the vacuum limit on the imaginary axis, without
any modular transformation hypothesis. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Filter Topology

def vertical (y : ℝ) : ℂ := I * y
def heatTerm (p : ℕ) (i : ℤ) (y : ℝ) := Real.exp (-(2*Real.pi/p*i)*y)
def heat (p : ℕ) (d : ℤ → ℕ) (y : ℝ) := ∑' i, (d i : ℝ)*heatTerm p i y

variable {p : ℕ} {d : ℤ → ℕ}

theorem vertical_mem {y : ℝ} (pos : 0 < y) : vertical y ∈ upper := by
  simpa [upper,vertical] using pos

theorem term_vertical (p : ℕ) (i : ℤ) (y : ℝ) :
    term p i (vertical y) = (heatTerm p i y : ℂ) := by
  rw [term,vertical,freq,heatTerm,ofReal_exp]
  push_cast
  congr 1
  linear_combination (2*(Real.pi:ℂ)*i*y/p) * I_sq

theorem heat_sum (h : Converges p d) {y : ℝ} (pos : 0 < y) :
    Summable (fun i => (d i : ℝ)*heatTerm p i y) := by
  have a := (h _ (vertical_mem pos)).norm
  apply a.congr
  intro i
  rw [norm_mul,term_vertical,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ heatTerm p i y from (Real.exp_pos _).le)]
  simp

theorem scalar_vertical (p : ℕ) (d : ℤ → ℕ) (y : ℝ) :
    scalar p d (vertical y) = (heat p d y : ℂ) := by
  simp [scalar,heat,term_vertical,ofReal_tsum]

theorem heat_nonneg (p : ℕ) (d : ℤ → ℕ) (y : ℝ) : 0 ≤ heat p d y :=
  tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem heat_decreases (hp : 0 < p) (h : Converges p d) (live : ∃ i, d i ≠ 0)
    (support : ∀ i, d i ≠ 0 → 0 < i) {y z : ℝ} (pos : 0 < y) (lt : y < z) :
    heat p d z < heat p d y := by
  have strict (i : ℤ) (ne : d i ≠ 0) :
      (d i : ℝ)*heatTerm p i z < (d i : ℝ)*heatTerm p i y := by
    have hi := support i ne
    unfold heatTerm
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left lt (neg_neg_of_pos (by positivity)))
  obtain ⟨i,hi⟩ := live
  apply Summable.tsum_lt_tsum _ (strict i hi) (heat_sum h (pos.trans lt)) (heat_sum h pos)
  intro j
  by_cases e : d j = 0
  · simp [e]
  · exact (strict j e).le

theorem heat_shift (hp : 0 < p) (i : ℤ) (y : ℝ) :
    Real.exp (-(2*Real.pi)*y) * heatTerm p i y = heatTerm p (i+p) y := by
  have nz : (p:ℝ) ≠ 0 := by positivity
  unfold heatTerm
  rw [← Real.exp_add]
  push_cast
  congr 1
  field_simp
  ring

theorem vacuum_limit (hp : 0 < p) (h : Converges p d)
    (support : ∀ i, d i ≠ 0 → -(p:ℤ) ≤ i) :
    Tendsto (fun n : ℕ => Real.exp (-(2*Real.pi)*(n+1:ℝ)) * heat p d (n+1:ℝ))
      atTop (𝓝 (d (-(p:ℤ)) : ℝ)) := by
  let f (n : ℕ) (i : ℤ) := (d i : ℝ)*heatTerm p (i+p) (n+1:ℝ)
  let g (i : ℤ) : ℝ := if i = -(p:ℤ) then d i else 0
  have bound : Summable (fun i => f 0 i) := by
    apply ((heat_sum h (y := 1) one_pos).mul_left (Real.exp (-(2*Real.pi)*1))).congr
    intro i
    simp only [f,Nat.cast_zero,zero_add,mul_left_comm (Real.exp _),heat_shift hp]
  have each (i : ℤ) : Tendsto (fun n => f n i) atTop (𝓝 (g i)) := by
    by_cases e : i = -(p:ℤ)
    · subst i
      simp [f,g,heatTerm]
    by_cases ne : d i = 0
    · simp [f,g,ne,e]
    have hi : 0 < i+p := by have := support i ne; omega
    have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have l := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (t.const_mul_atTop (show 0 < 2*Real.pi/p*((i+(p:ℤ):ℤ):ℝ) by positivity))
    simpa only [f,g,ite_eq_right e,heatTerm,neg_mul,Function.comp_def,mul_zero] using
      l.const_mul (d i : ℝ)
  have lim := tendsto_tsum_of_dominated_convergence bound each (Eventually.of_forall (by
    intro n i
    by_cases e : d i = 0
    · simp [f,e]
    have hi : 0 ≤ i+p := by have := support i e; omega
    simp only [f,heatTerm,Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ (d i : ℝ)*Real.exp (-(2*Real.pi/p*((i+(p:ℤ):ℤ):ℝ))*((n:ℝ)+1))),
      Nat.cast_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by simp) (neg_nonpos.mpr (by positivity)))) (by positivity)))
  have eq (n : ℕ) : Real.exp (-(2*Real.pi)*(n+1:ℝ)) * heat p d (n+1:ℝ) = ∑' i, f n i := by
    unfold heat
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [mul_left_comm,heat_shift hp]
  simp_rw [eq]
  have v : ∑' i, g i = (d (-(p:ℤ)) : ℝ) := by simp [g]
  rw [← v]
  exact lim

#print axioms heat_decreases
#print axioms vacuum_limit
end MonsterRoute.Torsion
