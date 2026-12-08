import ShiftSides
import TraceDelay

/-! Write both halves of the thermal coefficient in a form suitable
for the trace recurrence. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries

theorem repeats_scale (d : ℕ → ℕ) (a : ℕ → ℂ) (c : ℂ) :
    repeats d (fun i => c * a i) = C c * repeats d a := by
  ext k
  rw [coeff_C_mul,repeats,repeats,coeff_mk,coeff_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp

variable {N : ℕ}

def weight (s : Side N) (ε : ℂ) (m i : ℕ) :=
  ((i:ℂ)+1) * ((ε*((i:ℂ)+(s.b:ℂ)))^m / m.factorial)

theorem weighted (s : Side N) (ε : ℂ) (m : ℕ) :
    repeats s.d (weight s ε m) = C (ε^m/m.factorial) * s.sideSeries m := by
  rw [Side.sideSeries,← repeats_scale]
  congr 1
  funext i
  unfold weight
  rw [mul_pow]
  ring

theorem halves (l r : Side N) (m : ℕ) :
    thermalSeries l r m = repeats l.d (weight l (-1) m) + repeats r.d (weight r 1 m) := by
  rw [weighted,weighted,one_pow,thermalSeries,mul_add,← mul_assoc,← map_mul]
  rw [show (1/(m.factorial:ℂ))*(-1)^m = (-1)^m/m.factorial by ring]

theorem distance (hn : 0 < N) (s : Side N) (i : ℕ) :
    ((s.d i:ℤ):ℂ)/N = (i:ℂ)+(s.b:ℂ) := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := congrArg Complex.ofReal (s.law i)
  push_cast at h ⊢
  rw [h,mul_div_cancel_left₀ _ nz]

#print axioms halves
end MonsterRoute.Heat
