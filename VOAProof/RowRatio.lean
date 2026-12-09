import RowCommutant

/-! Translating both indices of TST turns the twist ratio into a grading
of every occupied fusion channel, even before all labels are invertible. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
set_option maxHeartbeats 1800000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J] (D : RowData J)

structure Translation where
  p : Equiv.Perm J
  rule : ∀ x y, D.N (p 0) x y = if y = p x then 1 else 0

theorem product (a x y : J) :
    ∑ z, D.N a x z * D.d z y = D.d x y * D.d a y := by
  have h : D.N a * D.S = D.S * diagonal (D.d a) := D.eigen a
  have e : ∑ z, D.N a x z * D.S z y = D.S x y * D.d a y := by
    rw [← Matrix.mul_apply,h,Matrix.mul_diagonal]
  apply mul_left_cancel₀ (D.first y)
  rw [mul_sum,← mul_assoc,← D.character,← e]
  apply sum_congr rfl
  intro z _
  rw [D.character z,mul_left_comm]

theorem independent_d (c : J → ℂ) (h : ∀ y, ∑ x, c x * D.d x y = 0) (x : J) :
    c x = 0 := by
  apply D.independent c _ x
  intro y
  calc
    _ = D.S 0 y * ∑ z, c z * D.d z y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      rw [D.character z,mul_left_comm]
    _ = 0 := by rw [h,mul_zero]

namespace Translation
variable {D : RowData J} (P : Translation D)

theorem shift (x y : J) (M : Mat J) :
    (D.N (P.p 0) * M) x y = M (P.p x) y := by
  simp [Matrix.mul_apply,P.rule]

theorem shift_col (x y : J) (M : Mat J) :
    (M * D.N (P.p 0)) x (P.p y) = M x y := by
  simp [Matrix.mul_apply,P.rule]

theorem both (x y : J) : D.K (P.p x) (P.p y) = D.K x y := by
  rw [← P.shift _ _ D.K,D.commK,P.shift_col]

theorem scale (x y : J) : D.S (P.p x) y = D.S x y * D.d (P.p 0) y := by
  have h : D.N (P.p 0) * D.S = D.S * diagonal (D.d (P.p 0)) := D.eigen _
  rw [← P.shift _ _ D.S,h,Matrix.mul_diagonal]

def ratio (x : J) : ℂ := D.T (P.p x) * D.T 0 / (D.T (P.p 0) * D.T x)

theorem nonzero (x : J) : P.ratio x ≠ 0 :=
  div_ne_zero (mul_ne_zero (D.nz _) (D.nz _)) (mul_ne_zero (D.nz _) (D.nz _))

theorem change_column (x y : J) :
    P.ratio x * D.d x (P.p y) = D.d x y := by
  have e := P.both x y
  have f := P.both 0 y
  rw [D.entry,D.entry,P.scale,D.character x (P.p y),D.character x y] at e
  rw [D.entry,D.entry,P.scale] at f
  rw [ratio,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero (D.nz _) (D.nz _))]
  apply mul_right_cancel₀ (mul_ne_zero (D.first y) (D.nz y))
  linear_combination D.T (P.p 0) * e - D.T (P.p x) * D.d x (P.p y) * f

theorem grade (a x z : J) (live : D.N a x z ≠ 0) :
    P.ratio z = P.ratio a * P.ratio x := by
  have f (y : J) : ∑ w, (D.N a x w * (P.ratio w - P.ratio a * P.ratio x)) *
      D.d w y = 0 := by
    obtain ⟨v,rfl⟩ := P.p.surjective y
    calc
      _ = (∑ w, D.N a x w * D.d w v) -
          P.ratio a * P.ratio x * (∑ w, D.N a x w * D.d w (P.p v)) := by
        rw [mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro w _
        rw [← P.change_column w v]
        ring
      _ = 0 := by
        rw [D.product,D.product,← P.change_column x v,← P.change_column a v]
        ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (D.independent_d _ f z)).resolve_left live)

theorem unit : P.ratio 0 = 1 :=
  div_self (mul_ne_zero (D.nz _) (D.nz _))

theorem dual (x : J) : P.ratio x * P.ratio (D.dual x) = 1 := by
  rw [← P.grade x (D.dual x) 0 (by rw [D.hit]; exact one_ne_zero),P.unit]

#print axioms change_column
#print axioms grade
end Translation
end MonsterRoute.Fusion.RowData
