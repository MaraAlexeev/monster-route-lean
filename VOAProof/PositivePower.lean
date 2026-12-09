import EnlargeTwist
import TwistTuple

/-! Positivity for samples descends to every cyclic subgroup.
No sample existence or congruence of generator bottoms is assumed. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n m d : ℕ}

def pad_sample (s : Sample g m) (pm : 0 < m) (pd : 0 < d)
    (eq : n = d*m) (per : g^m = 1) : Sample g n where
  carrier := s.carrier
  twist := enlarge s.twist pm pd eq per
  simple := by
    intro S stable
    apply s.simple S
    intro u k x hx
    rw [← padded_on s.twist pd u k]
    exact stable u ((d:ℤ)*k) x hx
  w := s.w
  low := s.low
  x := s.x
  mem := s.mem
  ne := s.ne

theorem positive_power (pn : 0 < n) (ord : orderOf g = n)
    (pos : ∀ j : ℕ, 0 < j → j < n → ∀ s : Sample (g^j) n, 0 < s.w.re)
    (i : ℕ) (om : orderOf (g^i) = m) :
    ∀ j : ℕ, 0 < j → j < m → ∀ s : Sample ((g^i)^j) m, 0 < s.w.re := by
  intro j pj lt s
  have pm : 0 < m := by omega
  have per : (g^i)^m = 1 := om ▸ pow_orderOf_eq_one (g^i)
  have dv : m ∣ n := by
    rw [← om,orderOf_dvd_iff_pow_eq_one,← pow_mul,mul_comm,pow_mul,← ord,
      pow_orderOf_eq_one,one_pow]
  obtain ⟨d,eq⟩ := dv
  have pd : 0 < d := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at eq; omega)
  let t := pad_sample s pm pd (eq.trans (mul_comm _ _)) (by
    rw [← pow_mul,mul_comm j,pow_mul,per,one_pow])
  have same : g^(i*j % n) = (g^i)^j := by rw [← ord,pow_mod_orderOf,pow_mul]
  have nz : 0 < i*j % n := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero] at same
    have h := orderOf_dvd_iff_pow_eq_one.mpr same.symm
    rw [om] at h
    exact (Nat.not_le_of_gt lt) (Nat.le_of_dvd pj h)
  have h := pos _ nz (Nat.mod_lt _ pn)
  rw [same] at h
  exact h t

#print axioms pad_sample
#print axioms positive_power
end MonsterRoute.Fractional
