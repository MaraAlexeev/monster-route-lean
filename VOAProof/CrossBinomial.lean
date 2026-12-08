import VOA.Moonshine.HeisenbergTwistedModuleReduction

/-! The binomial identity that reverses the two insertions in
intertwining Jacobi. Reflect the second binomial and apply the
ordinary complex Vandermonde identity on each antidiagonal. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.TwistedReduction Finset

theorem reflected (x : ℂ) (d : ℕ) :
    cbinom x d = (-1:ℂ)^d * cbinom ((d:ℂ)-1-x) d := by
  unfold cbinom
  rw [← mul_div_assoc,← prod_range_reflect (fun i : ℕ => x-i) d,
    pow_eq_prod_const,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem reverse_binomial (K q : ℂ) (d : ℕ) :
    ∑ p ∈ antidiagonal d, cbinom K p.1 * (-1:ℂ)^p.1 * cbinom (K+q-p.1) p.2 =
      cbinom q d := by
  conv_rhs => rw [reflected,show (d:ℂ)-1-q = K+((d:ℂ)-1-(K+q)) by ring,cbinom_add,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [reflected (K+q-p.1),← hp,pow_add,Nat.cast_add,
    show (p.2:ℂ)-1-(K+q-p.1) = (p.1:ℂ)+p.2-1-(K+q) by ring]
  ring

variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem reverse_sum (K q : ℂ) (f : ℕ → A) (N : ℕ) (stop : ∀ j ≥ N, f j = 0) :
    (∑ i ∈ range N, cbinom K i •
      ∑ j ∈ range N, ((-1:ℂ)^i * cbinom (K+q-i) j) • f (i+j)) =
      ∑ d ∈ range N, cbinom q d • f d := by
  simp only [smul_sum,smul_smul,← mul_assoc]
  rw [sum_range_sq_eq_sum_antidiagonal N
    (fun i j => (cbinom K i * (-1:ℂ)^i * cbinom (K+q-i) j) • f (i+j))
    (fun i j h => by rw [stop _ h,smul_zero])]
  refine sum_congr rfl fun d _ => ?_
  rw [← reverse_binomial K q d,sum_smul]
  exact sum_congr rfl fun p hp => by rw [mem_antidiagonal.mp hp]

#print axioms reverse_sum
end MonsterRoute.PowerSectors.Desc
end
