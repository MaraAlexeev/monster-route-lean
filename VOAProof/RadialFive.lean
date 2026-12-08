import QuarticTrace

/-! The fifth moment of a quadratic form on the sphere. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4096
variable {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J ℂ)

def fifth {R : Type} [CommRing R] (t : ℕ → R) :=
  t 1 ^ 5 + 20*t 1^3*t 2 + 60*t 1*t 2^2 + 80*t 1^2*t 3 +
    160*t 2*t 3 + 240*t 1*t 4 + 384*t 5

omit [DecidableEq J] in
theorem scale80 (f : MvPolynomial J ℂ) : lap A (80 * f) = 80 * lap A f := lap_num A f 80

omit [DecidableEq J] in
theorem scale10 (f : MvPolynomial J ℂ) : lap A (10 * f) = 10 * lap A f := lap_num A f 10

theorem act03 (h : Aᵀ = A) :
    lap A (form A 0 * (form A 3)) =
      2 * (tr A 1 * (form A 3)) +
      2 * (tr A 4 * (form A 0)) +
      8 * (form A 4) := by
  simp only [lap_mul A _ _ h,act A h,combine A h]
  ring

theorem act12 (h : Aᵀ = A) :
    lap A (form A 1 * (form A 2)) =
      2 * (tr A 2 * (form A 2)) +
      2 * (tr A 3 * (form A 1)) +
      8 * (form A 4) := by
  simp only [lap_mul A _ _ h,act A h,combine A h]
  ring

theorem act002 (h : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 2))) =
      4 * (tr A 1 * (form A 0 * (form A 2))) +
      8 * (form A 1 * (form A 2)) +
      2 * (tr A 3 * (form A 0 * (form A 0))) +
      16 * (form A 0 * (form A 3)) := by
  simp only [lap_mul A _ _ h,act A h,cross_right A h,combine A h]
  ring

theorem act011 (h : Aᵀ = A) :
    lap A (form A 0 * (form A 1 * (form A 1))) =
      2 * (tr A 1 * (form A 1 * (form A 1))) +
      4 * (tr A 2 * (form A 0 * (form A 1))) +
      16 * (form A 1 * (form A 2)) +
      8 * (form A 0 * (form A 3)) := by
  simp only [lap_mul A _ _ h,act A h,cross_right A h,combine A h]
  ring

theorem act0001 (h : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 0 * (form A 1)))) =
      6 * (tr A 1 * (form A 0 * (form A 0 * (form A 1)))) +
      24 * (form A 0 * (form A 1 * (form A 1))) +
      2 * (tr A 2 * (form A 0 * (form A 0 * (form A 0)))) +
      24 * (form A 0 * (form A 0 * (form A 2))) := by
  simp only [lap_mul A _ _ h,act A h,cross_right A h,combine A h]
  ring

theorem act00000 (h : Aᵀ = A) :
    lap A (form A 0 * (form A 0 * (form A 0 * (form A 0 * (form A 0))))) =
      10 * (tr A 1 * (form A 0 * (form A 0 * (form A 0 * (form A 0))))) +
      80 * (form A 0 * (form A 0 * (form A 0 * (form A 1)))) := by
  simp only [lap_mul A _ _ h,act A h,cross_right A h,combine A h]
  ring

theorem radial5 (s : Aᵀ = A) :
    repeatLap A 5 (form A 0 ^ 5) = C (3840 * fifth (traces A)) := by
  rw [show form A 0 ^ 5 = form A 0 * (form A 0 * (form A 0 * (form A 0 * (form A 0)))) by ring]
  simp only [repeatLap,lap_add,scale2,scale4,scale6,scale8,scale10,scale16,scale24,scale48,scale80,tr_mul,
    act03 A s,
    act12 A s,
    act002 A s,
    act011 A s,
    act0001 A s,
    act00000 A s,
    act00 A s,
    act01 A s,
    act02 A s,
    act11 A s,
    act000 A s,
    act001 A s,
    act0000 A s,act A s]
  simp only [fifth,tr,traces,map_mul,map_add,map_pow,map_ofNat]
  ring

#print axioms radial5
end MonsterRoute.Canonical.Quartic
