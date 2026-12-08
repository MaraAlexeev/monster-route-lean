import QuadraticContract

/-! A contraction either closes one factor into a trace or joins two
factors. These are the only products needed through degree eight. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {J : Type} [Fintype J] [DecidableEq J]

variable (A : Matrix J J ℂ)
def form (i : ℕ) := q (A^i)
def tr (i : ℕ) : MvPolynomial J ℂ := C (A^i).trace

theorem tr_mul (i) (f : MvPolynomial J ℂ) :
    lap A (tr A i * f) = tr A i * lap A f := lap_const _ _ _

theorem act (s : Aᵀ = A) (i : ℕ) : lap A (form A i) = 2 * tr A (i+1) := by
  unfold form tr
  rw [lap_q A _ (by rw [Matrix.transpose_pow,s]),pow_succ']

theorem combine (s : Aᵀ = A) (i j : ℕ) :
    cross A (form A i) (form A j) = 4 * form A (i+j+1) := by
  unfold form
  rw [cross_q A _ _ (by rw [Matrix.transpose_pow,s]) (by rw [Matrix.transpose_pow,s]),
    ← pow_succ',← pow_add,add_assoc]

omit [DecidableEq J] in
theorem cross_right (s : Aᵀ = A) (f g h : MvPolynomial J ℂ) :
    cross A f (g*h) = g * cross A f h + h * cross A f g := by
  rw [cross_comm A f _ s,cross_mul,cross_comm A h f s,cross_comm A g f s]

theorem act00 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 0)) =
      4 * (tr A 1 * (form A 0)) +
      8 * (form A 1) := by
  simp only [lap_mul A _ _ s,act A s,combine A s]
  ring

theorem act01 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 1)) =
      2 * (tr A 1 * (form A 1)) +
      8 * (form A 2) +
      2 * (tr A 2 * (form A 0)) := by
  simp only [lap_mul A _ _ s,act A s,combine A s]
  ring

theorem act02 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 2)) =
      2 * (tr A 1 * (form A 2)) +
      8 * (form A 3) +
      2 * (tr A 3 * (form A 0)) := by
  simp only [lap_mul A _ _ s,act A s,combine A s]
  ring

theorem act11 (s : Aᵀ = A) :
    lap A (form A 1 * (form A 1)) =
      4 * (tr A 2 * (form A 1)) +
      8 * (form A 3) := by
  simp only [lap_mul A _ _ s,act A s,combine A s]
  ring

theorem act000 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 0))) =
      6 * (tr A 1 * (form A 0 * (form A 0))) +
      24 * (form A 0 * (form A 1)) := by
  simp only [lap_mul A _ _ s,act A s,cross_right A s,combine A s]
  ring

theorem act001 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 1))) =
      4 * (tr A 1 * (form A 0 * (form A 1))) +
      8 * (form A 1 * (form A 1)) +
      16 * (form A 0 * (form A 2)) +
      2 * (tr A 2 * (form A 0 * (form A 0))) := by
  simp only [lap_mul A _ _ s,act A s,cross_right A s,combine A s]
  ring

theorem act0000 (s : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 0 * (form A 0)))) =
      8 * (tr A 1 * (form A 0 * (form A 0 * (form A 0)))) +
      48 * (form A 0 * (form A 0 * (form A 1))) := by
  simp only [lap_mul A _ _ s,act A s,cross_right A s,combine A s]
  ring

end MonsterRoute.Canonical.Quartic
