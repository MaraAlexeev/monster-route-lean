import CurrentTrace
import PrimePhases

/-! At prime order the frame is forced up to multiplicity.
The only possible primes are 2, 3, 5, 7 and 13. The first
twisted energy is exactly 1 + 1/p. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Fractional
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def AllowedPrime (p : ℕ) := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13

private theorem classify_prime {p : ℕ} (hp : p.Prime) (h : p-1 ∣ 24) : AllowedPrime p := by
  have := Nat.le_of_dvd (by decide : 0 < 24) h
  have t : ∀ i : Fin 26, i.val.Prime → i.val-1 ∣ 24 →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 13 := by decide
  exact t ⟨p,by omega⟩ hp h

private theorem sum_quadratic (p : ℤ) (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i:ℤ)+1)*(p-(i+1)) = (n:ℤ)*(n+1)*(3*p-2*n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem prime_energy {p a : ℕ} {g : Aut leechVOA} (hp : p.Prime)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < p ∧ (F.b i).val ∈ g.twistedEigenspace p (r i))
    (eq : Balance p a r) : AllowedPrime p ∧ a = p+1 := by
  have h (i) := And.intro (ph i).1 (ph i).2.1
  obtain ⟨z,tr⟩ := phase_trace F r ph
  have m := equal_mult hp r h tr
  have count := collect r h (fun _ => (1:ℤ))
  simp only [mul_one,m,Finset.sum_const,Finset.card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one,mul_one] at count
  have dvd : p-1 ∣ 24 := by
    have d : ((p-1:ℕ):ℤ) ∣ (24:ℤ) := ⟨-z,by
      rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      norm_num at count
      simpa only [mul_neg] using count⟩
    exact_mod_cast d
  refine ⟨classify_prime hp dvd,?_⟩
  unfold Balance at eq
  rw [collect r h (fun j => (j:ℤ)*((p:ℤ)-j))] at eq
  simp_rw [m] at eq
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => ((i+1:ℕ):ℤ)*((p:ℤ)-((i+1:ℕ):ℤ)))] at eq
  simp only [Nat.cast_add,Nat.cast_one] at eq
  have q := sum_quadratic p (p-1)
  rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at q
  norm_num at count
  have u : 24*(p:ℤ)*a = 24*(p:ℤ)*(p+1) := by
    linear_combination 6*eq - z*q - (p:ℤ)*(p+1)*count
  have nz : 24*(p:ℤ) ≠ 0 := by have := hp.pos; positivity
  exact_mod_cast mul_left_cancel₀ nz u

theorem prime_reduction {p : ℕ} {y} (hp : p.Prime) (s : Edge leechPoint p y) (q : Quiet y) :
    AllowedPrime p := by
  obtain ⟨g,_,_,Y,_,rfl,e,cy⟩ := concrete_leech s q
  have quiet : Y.quiet := by
    exact quiet_iff.mp q
  obtain ⟨F,r,a,ph,_,eq,_⟩ := leech_spectrum (Y := Y) cy quiet
  exact (prime_energy hp F r ph eq).1

#print axioms prime_energy
#check prime_energy
#print axioms prime_reduction
end MonsterRoute.Canonical
