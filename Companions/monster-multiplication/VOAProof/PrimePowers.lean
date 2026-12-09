import PrimeUnified
import EnlargeTwist

/-! The sample hypothesis need only cover generators of admissible
actions. Every nonidentity power is itself admissible. This follows by
padding its hypothetical twists and reading the detected ordinary row. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n i m : ℕ}

theorem pad_sample (hn : 0 < n) (d : m ∣ n) (per : g^m = 1) (s : Sample g m) :
    ∃ t : Sample g n, t.w = s.w := by
  obtain ⟨k,hk⟩ := d
  have eq : n = k*m := by rw [hk,mul_comm]
  have p := Nat.pos_of_mul_pos_left (eq ▸ hn : 0 < k*m)
  have q := Nat.pos_of_mul_pos_right (eq ▸ hn : 0 < k*m)
  have pm : 0 < m := by omega
  have pk : 0 < k := by omega
  let t : Sample g n :=
    { carrier := s.carrier
      twist := enlarge s.twist pm pk eq per
      simple := fun S h => s.simple S (fun u j x hx => by
        have a : padded s.twist k u ((k:ℤ)*j) x ∈ S := h u _ x hx
        rwa [padded_on _ pk] at a)
      w := s.w
      low := s.low
      x := s.x
      mem := s.mem
      ne := s.ne }
  exact ⟨t,rfl⟩

theorem AdmissibleTurn_high (adm : AdmissibleTurn X g n) (moving : g^i ≠ 1)
    (s : Sample (g^i) m) (d : m ∣ n) (per : (g^i)^m = 1) : 0 < s.w.re := by
  have pos := lt_trans zero_lt_one adm.1
  obtain ⟨t,h⟩ := pad_sample pos d per s
  rw [← h]
  have eq : g^i = g^(i%n) := pow_eq_pow_mod i (by rw [← adm.2.1,pow_orderOf_eq_one])
  have ne : i%n ≠ 0 := fun e => moving (by rw [eq,e,pow_zero])
  suffices ∀ a : Sample (g^i) n, 0 < a.w.re from this t
  rw [eq]
  exact adm.2.2.1 _ (Nat.pos_of_ne_zero ne) (Nat.mod_lt i pos)

private theorem smaller_denominator {w : ℂ} {j : ZMod n} {k : ℤ}
    (pn : 0 < n) (pm : 0 < m) (z : ((m*i:ℕ):ZMod n) = 0)
    (eq : w = (((i:ZMod n)*j).val:ℂ)/n + k) (pos : 0 < w.re) :
    ∃ l : ℕ, w = (l:ℂ)/m := by
  let _ : NeZero n := ⟨pn.ne'⟩
  have d : n ∣ m*((i:ZMod n)*j).val := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,← Nat.cast_mul,z,zero_mul]
  obtain ⟨b,h⟩ := d
  have e : (m:ℂ)*(((i:ZMod n)*j).val:ℂ) = n*b := by exact_mod_cast h
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pn.ne'
  have nm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pm.ne'
  let a : ℤ := b+k*m
  have t : (a:ℂ) = (m:ℂ)*w := by
    dsimp [a]
    rw [eq]
    push_cast
    field_simp
    linear_combination -e
  have r := congrArg Complex.re t
  simp at r
  have pa : 0 < (a:ℝ) := by rw [r];exact mul_pos (by exact_mod_cast pm) pos
  have na : 0 ≤ a := by exact_mod_cast pa.le
  have c : (a.toNat:ℂ) = a := by rw [← Int.cast_natCast,Int.toNat_of_nonneg na]
  exact ⟨a.toNat,(eq_div_iff nm).mpr (by rw [c,t,mul_comm])⟩

variable [NeZero n] {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

theorem SourceCover.admissible_power (A : SourceCover I L)
    (hx : Good X) (adm : AdmissibleTurn X g n) (fusion : GeneratorSupport U L)
    (res : ∀ x, ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k)
    (moving : g^i ≠ 1) : AdmissibleTurn X (g^i) (orderOf (g^i)) := by
  have pn := NeZero.pos n
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  let m := orderOf (g^i)
  have d : m ∣ n := by rw [← adm.2.1];exact orderOf_pow_dvd _
  have pm := Nat.pos_of_dvd_of_pos d pn
  have one : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨pm.ne',fun e => moving (orderOf_eq_one_iff.mp e)⟩
  have p : (g^i)^m = 1 := pow_orderOf_eq_one _
  refine ⟨one,rfl,?_,?_⟩
  · intro j pj lt
    rw [← pow_mul]
    have ne : g^(i*j) ≠ 1 := by
      rw [pow_mul]
      exact pow_ne_one_of_lt_orderOf pj.ne' lt
    exact fun s => AdmissibleTurn_high adm ne s d
      (by rw [pow_mul,pow_right_comm,p,one_pow])
  intro s
  obtain ⟨a,h⟩ := pad_sample pn d p s
  obtain ⟨P⟩ := ground_lift a hx per
  obtain ⟨j,e⟩ := (A.read_row hx per fusion adm.1 res a P).1
  obtain ⟨k,r⟩ := res (i,j)
  have z : ((m*i:ℕ):ZMod n) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    rw [← adm.2.1]
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,p]
  exact smaller_denominator pn pm z (h.symm.trans (e.trans r)) (AdmissibleTurn_high adm moving s d p)

#print axioms pad_sample
#print axioms SourceCover.admissible_power
end MonsterRoute.Canonical.Subdivision
