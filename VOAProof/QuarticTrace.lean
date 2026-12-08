import QuadraticPowers

/-! Contracting the radial powers through degree eight gives the
first four spherical moment numerators, using polynomial identities
over the complex numbers throughout. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096
variable {J : Type} [Fintype J] [DecidableEq J]

variable (A : Matrix J J ℂ)
def repeatLap : ℕ → MvPolynomial J ℂ → MvPolynomial J ℂ
  | 0, f => f
  | n+1, f => repeatLap n (lap A f)

omit [DecidableEq J] in
theorem repeat_sum {I : Type} (S : Finset I) (f : I → MvPolynomial J ℂ) (n : ℕ) :
    repeatLap A n (∑ i ∈ S, f i) = ∑ i ∈ S, repeatLap A n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [repeatLap,lap_sum,ih]

omit [DecidableEq J] in
theorem repeat_const (c : ℂ) (f : MvPolynomial J ℂ) (n : ℕ) :
    repeatLap A n (C c * f) = C c * repeatLap A n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [repeatLap,lap_const,ih,repeatLap]

theorem read_linear (x : J → ℂ) (n : ℕ) :
    repeatLap A n (lin x ^ (2*n)) = C (((2*n).factorial : ℂ) * val A x ^ n) := by
  induction n with
  | zero => simp [repeatLap]
  | succ n ih =>
    rw [Nat.mul_succ,repeatLap,lap_lin,repeat_const,ih,← map_mul,
      Nat.factorial_succ,Nat.factorial_succ]
    congr 1
    push_cast
    ring

def numerator {R : Type} [CommRing R] (t : ℕ → R) : ℕ → R
  | 1 => t 1
  | 2 => t 1 ^ 2 + 2 * t 2
  | 3 => t 1 ^ 3 + 6 * t 1 * t 2 + 8 * t 3
  | 4 => t 1 ^ 4 + 12 * t 1 ^ 2 * t 2 + 12 * t 2 ^ 2 + 32 * t 1 * t 3 + 48 * t 4
  | _ => 0

def traces (i : ℕ) := (A^i).trace

omit [DecidableEq J] in
theorem scale2 (f : MvPolynomial J ℂ) : lap A (2 * f) = 2 * lap A f := lap_num A f 2
omit [DecidableEq J] in
theorem scale4 (f : MvPolynomial J ℂ) : lap A (4 * f) = 4 * lap A f := lap_num A f 4
omit [DecidableEq J] in
theorem scale6 (f : MvPolynomial J ℂ) : lap A (6 * f) = 6 * lap A f := lap_num A f 6
omit [DecidableEq J] in
theorem scale8 (f : MvPolynomial J ℂ) : lap A (8 * f) = 8 * lap A f := lap_num A f 8
omit [DecidableEq J] in
theorem scale16 (f : MvPolynomial J ℂ) : lap A (16 * f) = 16 * lap A f := lap_num A f 16
omit [DecidableEq J] in
theorem scale24 (f : MvPolynomial J ℂ) : lap A (24 * f) = 24 * lap A f := lap_num A f 24
omit [DecidableEq J] in
theorem scale48 (f : MvPolynomial J ℂ) : lap A (48 * f) = 48 * lap A f := lap_num A f 48

set_option maxHeartbeats 1600000
theorem radial1 (s : Aᵀ = A) :
    repeatLap A 1 (form A 0 ^ 1) = C (2 * numerator (traces A) 1) := by
  rw [show form A 0 ^ 1 = form A 0 by ring]
  simp only [repeatLap,act A s]
  simp only [numerator,tr,traces,map_mul,map_ofNat]

theorem radial2 (s : Aᵀ = A) :
    repeatLap A 2 (form A 0 ^ 2) = C (8 * numerator (traces A) 2) := by
  rw [show form A 0 ^ 2 = form A 0 * (form A 0) by ring]
  simp only [repeatLap,lap_add,scale4,scale8,tr_mul,act00 A s,act A s]
  simp only [numerator,tr,traces,map_mul,map_add,map_pow,map_ofNat]
  ring

theorem radial3 (s : Aᵀ = A) :
    repeatLap A 3 (form A 0 ^ 3) = C (48 * numerator (traces A) 3) := by
  rw [show form A 0 ^ 3 = form A 0 * (form A 0 * (form A 0)) by ring]
  simp only [repeatLap,lap_add,scale2,scale4,scale6,scale8,scale24,tr_mul,act00 A s,act01 A s,act000 A s,act A s]
  simp only [numerator,tr,traces,map_mul,map_add,map_pow,map_ofNat]
  ring

theorem radial4 (s : Aᵀ = A) :
    repeatLap A 4 (form A 0 ^ 4) = C (384 * numerator (traces A) 4) := by
  rw [show form A 0 ^ 4 = form A 0 * (form A 0 * (form A 0 * (form A 0))) by ring]
  simp only [repeatLap,lap_add,scale2,scale4,scale6,scale8,scale16,scale24,scale48,tr_mul,act00 A s,act01 A s,act02 A s,act11 A s,act000 A s,act001 A s,act0000 A s,act A s]
  simp only [numerator,tr,traces,map_mul,map_add,map_pow,map_ofNat]
  ring

#print axioms radial4
end MonsterRoute.Canonical.Quartic
