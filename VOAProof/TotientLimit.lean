import PrimePhases

/-! Only finitely many root orders can have a cyclotomic block
fitting in 24 dimensions. At most one factor of two is lost. -/
namespace MonsterRoute.Canonical.Quartic

theorem totient_estimate (n : ℕ) :
    n ≤ n.totient^2 ∨ (2 ∣ n ∧ n ≤ 2*n.totient^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact Or.inl (by omega)
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow hp (by omega),Nat.succ_sub_one]
      have pos := pow_pos hp.pos k
      have sq : p^k ≤ (p^k)^2 := by nlinarith
      by_cases e : p = 2
      · subst p
        exact Or.inr ⟨dvd_pow_self _ (by omega),by rw [pow_succ]; norm_num; linarith⟩
      left
      have lo := hp.two_le
      have a : p ≤ (p-1)^2 := by
        have h : 2 ≤ p-1 := by omega
        nlinarith [show p = p-1+1 by omega]
      rw [pow_succ,mul_pow]
      exact Nat.mul_le_mul sq a
  | coprime a b _ _ cop ha hb =>
    rw [Nat.totient_mul cop,mul_pow]
    rcases ha with x|⟨p,x⟩ <;> rcases hb with y|⟨q,y⟩
    · exact Or.inl (Nat.mul_le_mul x y)
    · exact Or.inr ⟨dvd_mul_of_dvd_right q _,by nlinarith [Nat.mul_le_mul x y]⟩
    · exact Or.inr ⟨dvd_mul_of_dvd_left p _,by nlinarith [Nat.mul_le_mul x y]⟩
    · have t := Nat.dvd_gcd p q
      rw [cop.gcd_eq_one] at t
      omega

theorem totient_limit {d : ℕ} (h : d.totient ≤ 24) : d ≤ 1152 := by
  have t := totient_estimate d
  rcases t with t|⟨_,t⟩ <;> nlinarith

#print axioms totient_limit
end MonsterRoute.Canonical.Quartic
