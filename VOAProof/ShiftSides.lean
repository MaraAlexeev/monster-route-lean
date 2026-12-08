import ThermalSeries

/-! Positive integer delays on the two sides of a fractional mode. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

namespace Offset
variable {N : ℕ} (r : Fin N)

def shift : ℝ := (r.val:ℝ)/N

theorem bounds : -1 < shift r ∧ shift r < 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast r.pos
  have hr : (r.val:ℝ) < N := by exact_mod_cast r.isLt
  unfold shift
  exact ⟨lt_of_lt_of_le (show (-1:ℝ) < 0 by norm_num) (by positivity), (div_lt_iff₀ hn).mpr (by simp)⟩

def left : Side N where
  b := 1-shift r
  pos := sub_pos.mpr (bounds r).2
  d i := N*(i+1)-r.val
  large i := by
    have := Nat.le_mul_of_pos_left i r.pos
    rw [mul_add,mul_one]
    omega
  law i := by
    have le : r.val ≤ N*(i+1) := r.isLt.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
    rw [Nat.cast_sub le]
    unfold shift
    push_cast
    field_simp
    ring

def right : Side N where
  b := 1+shift r
  pos := by linarith [(bounds r).1]
  d i := N*(i+1)+r.val
  large i := by
    have := Nat.le_mul_of_pos_left (i+1) r.pos
    omega
  law i := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
    unfold shift
    push_cast
    field_simp
    ring

theorem left_d (i : ℕ) : ((left r).d i:ℤ) = N*((i:ℤ)+1)-r.val := by
  have le : r.val ≤ N*(i+1) := r.isLt.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  simp [left,Nat.cast_sub le]

theorem right_d (i : ℕ) : ((right r).d i:ℤ) = N*((i:ℤ)+1)+r.val := by
  simp [right]

theorem choose (hn : 0 < N) (j : ℕ) : ∃ r : Fin N, ((r.val:ℤ)+j)%N = 0 := by
  have pos : 0 < (N:ℤ) := by omega
  have a := Int.emod_nonneg (-(j:ℤ)) pos.ne'
  have b := Int.emod_lt_of_pos (-(j:ℤ)) pos
  refine ⟨⟨(-(j:ℤ)%N).toNat,by omega⟩,?_⟩
  dsimp
  rw [Int.toNat_of_nonneg a,Int.emod_add_emod]
  simp

#print axioms choose
end Offset
end MonsterRoute.Heat
