import AxisHeat
import RecoverSplit
import ReflectingWeight
import ThreeNormalize

/-! On the actual character entries, a common linear label permutation
satisfying the modular relations must be standard inversion. -/
noncomputable section
namespace MonsterRoute.Torsion
open Three Complex Filter Topology Finset
variable {p : ℕ} [hp : Fact p.Prime] {d : Table p}

def rows (d : Table p) (z : ℂ) (x : Plane p) :=
  traceRow (entries d z) x.1 x.2

theorem max_row (d : Table p) (y : ℝ) (a b : ZMod p) :
    ‖rows d (vertical y) (a,b)‖ ≤ ‖rows d (vertical y) (a,0)‖ := by
  simp only [rows,traceRow,entries,scalar_vertical,zero_mul,AddChar.map_zero_eq_one,one_mul]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (heat_nonneg _ _ _),← Complex.ofReal_sum]
  exact le_abs_self _

theorem excess_eq (d : Table p) (y : ℝ) :
    excess (rows d (vertical y)) =
      (p:ℂ) * ((∑ j ∈ univ.erase (0:ZMod p), heat p (d 0 j) y : ℝ) : ℂ) := by
  unfold excess rows
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_row]
  rw [traceRow, ← add_sum_erase _ _ (mem_univ (0:ZMod p))]
  simp only [zero_mul,AddChar.map_zero_eq_one,one_mul,entries,scalar_vertical,Complex.ofReal_sum]
  ring

theorem excess_change (g : Grades d) (conv : ∀ a j, Converges p (d a j))
    (live : ∀ j, ∃ i, d 0 j i ≠ 0) :
    excess (rows d (vertical (1/2))) ≠ excess (rows d (vertical 2)) := by
  have decrease (j : ZMod p) (hj : j ∈ univ.erase 0) :
      heat p (d 0 j) 2 < heat p (d 0 j) (1/2) := by
    apply heat_decreases hp.out.pos (conv 0 j) (live j) _ (by norm_num) (by norm_num)
    intro i ne
    by_contra bad
    have j0 := (mem_erase.mp hj).1
    by_cases lo : i ≤ -(p:ℤ)
    · exact ne (by simp [g.vacuum _ _ i lo,j0])
    by_cases e : i = 0
    · subst i
      exact ne (g.quiet _ _ (Or.inl rfl))
    exact ne (g.integral j i (by omega) (by omega))
  have lt := sum_lt_sum_of_nonempty (show (univ.erase (0:ZMod p)).Nonempty from
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩) decrease
  rw [excess_eq, excess_eq]
  intro eq
  exact lt.ne' (ofReal_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) eq))

theorem row_limit (g : Grades d) (conv : ∀ a j, Converges p (d a j)) (x : Plane p) :
    Tendsto (fun n : ℕ => Real.exp (-(2*Real.pi)*(n+1:ℝ)) *
      ‖rows d (vertical (n+1:ℝ)) x‖) atTop (𝓝 (if x.1 = 0 then 1 else 0)) := by
  have e (j : ZMod p) := vacuum_limit hp.out.pos (conv x.1 j) (by
    intro i ne
    by_contra bad
    exact ne (by simp [g.vacuum _ _ i (by omega), show i ≠ -(p:ℤ) by omega]))
  have t := tendsto_finsetSum univ fun j _ =>
    ((continuous_ofReal.tendsto _).comp (e j)).const_mul (ZMod.stdAddChar (x.2*j))
  have v := t.norm
  simp only [Function.comp_def,ofReal_mul,mul_left_comm (ZMod.stdAddChar _),
    ← mul_sum,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at v
  have eq : (∑ j, ZMod.stdAddChar (x.2*j) * ((d x.1 j (-(p:ℤ)) : ℝ) : ℂ)) =
      if x.1 = 0 then 1 else 0 := by
    rw [sum_eq_single 0]
    · by_cases a : x.1 = 0 <;> simp [g.vacuum _ _ (-(p:ℤ)) le_rfl,a]
    · intro j _ ne
      simp [g.vacuum _ _ (-(p:ℤ)) le_rfl,ne]
    · simp
  rw [eq] at v
  simpa only [rows, traceRow,entries,scalar_vertical,apply_ite norm,norm_zero,norm_one] using v

theorem inv_vertical {y : ℝ} : -(vertical y)⁻¹ = vertical y⁻¹ := by
  simp [vertical,Complex.inv_I,mul_comm]

private theorem row_change (gr : Grades d) (conv : ∀ a j, Converges p (d a j))
    (live : ∀ j, ∃ i, d 0 j i ≠ 0) (g : Plane p ≃+ Plane p)
    (law : ∀ z ∈ upper, rows d (-z⁻¹) = rows d z ∘ g) :
    ∃ F : Plane p → ℂ, excess (F ∘ g) ≠ excess F := by
  refine ⟨rows d (vertical 2), ?_⟩
  have e := law (vertical 2) (vertical_mem (by norm_num : (0:ℝ)<2))
  rw [inv_vertical, ← one_div (2:ℝ)] at e
  rw [← e]
  exact excess_change gr conv live

private theorem row_max (g : Plane p ≃+ Plane p)
    (law : ∀ z ∈ upper, rows d (-z⁻¹) = rows d z ∘ g)
    (y : ℝ) (pos : 0 < y) (b : ZMod p) :
    ‖rows d (vertical y) (g (1,b))‖ ≤ ‖rows d (vertical y) (g (1,0))‖ := by
  have e := law (vertical y) (vertical_mem pos)
  rw [inv_vertical] at e
  have h := max_row d y⁻¹ 1 b
  rw [e] at h
  exact h

theorem force_S (gr : Grades d) (conv : ∀ a j, Converges p (d a j))
    (live : ∀ j, ∃ i, d 0 j i ≠ 0) (g : Plane p ≃+ Plane p) (rel : Relations g)
    (law : ∀ z ∈ upper, rows d (-z⁻¹) = rows d z ∘ g) : Inversion d := by
  let Y (n : ℕ) (x : Plane p) :=
    Real.exp (-(2*Real.pi)*(n+1:ℝ)) * ‖rows d (vertical (n+1:ℝ)) x‖
  have maxY (n : ℕ) (b : ZMod p) : Y n (g (1,b)) ≤ Y n (g (1,0)) :=
    mul_le_mul_of_nonneg_left (row_max g law (n+1:ℝ) (by positivity) b)
      (Real.exp_pos _).le
  have std := from_axis rel (row_change gr conv live g law) Y (row_limit gr conv) maxY
  refine ⟨conv, ?_⟩
  intro z hz
  apply recover (C := entries d z) (D := entries d (-z⁻¹))
  intro a b
  have e := congrFun (law z hz) (a,b)
  rw [Function.comp_apply,std] at e
  exact e

#print axioms excess_change
#print axioms row_limit
#print axioms force_S
end MonsterRoute.Torsion
