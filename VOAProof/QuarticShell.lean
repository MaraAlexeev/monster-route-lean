import QuarticTrace

/-! Apply the same repeated contraction to both sides of the
directional moment identity for the shortest Leech lines. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "J" => Fin (rank leech)

variable (S : System leech) (A : Matrix (Fin (rank leech)) (Fin (rank leech)) ℂ)

def sample (i : S.I) := val A (chargeCoord leech (S.v i))

theorem radial_zero : form A 0 = ∑ i : J, (X i : MvPolynomial J ℂ)^2 := by
  simp [form,q,row,lin,Matrix.one_apply,ite_mul,sq]

theorem evaluate (n k : ℕ) (h : ∀ x, S.M x (2*n) = (k : ℚ) * Kissing.Q (L := leech) x ^ n)
    (z : ℂ) (e : repeatLap A n (form A 0 ^ n) = C z) :
    ((2*n).factorial : ℂ) * ∑ i, sample S A i ^ n = k * z := by
  have t := transfer_moment S (fun i => (X i : MvPolynomial J ℂ)) n k h
  have d (x) : direction x (fun i => (X i : MvPolynomial J ℂ)) = lin (chargeCoord leech x) := rfl
  simp_rw [d,← radial_zero A] at t
  rw [show (k : MvPolynomial J ℂ) = C (k : ℂ) from (map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial J ℂ) k).symm] at t
  have u := congrArg (repeatLap A n) t
  rw [repeat_sum,repeat_const,e] at u
  simp only [read_linear,← map_mul,← map_sum,← Finset.mul_sum] at u
  simpa only [eval_C,sample] using congrArg (eval (fun _ => (0:ℂ))) u

theorem shell_moments (s : Aᵀ = A) :
    (∑ i, sample S A i ^ 1) = 16380 * numerator (traces A) 1 ∧
    (∑ i, sample S A i ^ 2) = 2520 * numerator (traces A) 2 ∧
    (∑ i, sample S A i ^ 3) = 360 * numerator (traces A) 3 ∧
    (∑ i, sample S A i ^ 4) = 48 * numerator (traces A) 4 := by
  have m1 := evaluate S A 1 16380
    (fun x => by simpa using (S.moments x).1) _ (radial1 A s)
  have m2 := evaluate S A 2 7560
    (fun x => by simpa using (S.moments x).2.1) _ (radial2 A s)
  have m3 := evaluate S A 3 5400
    (fun x => by simpa using (S.moments x).2.2.1) _ (radial3 A s)
  have m4 := evaluate S A 4 5040
    (fun x => by simpa using (S.moments x).2.2.2.1) _ (radial4 A s)
  norm_num [Nat.factorial] at m1 m2 m3 m4 ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination m1 / 2
  · linear_combination m2 / 24
  · linear_combination m3 / 720
  · linear_combination m4 / 40320

#print axioms shell_moments
end MonsterRoute.Canonical.Quartic
