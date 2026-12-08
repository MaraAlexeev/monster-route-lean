import PrimeEnergy
import ExactSpectrum

/-! There are no gaps above the first level on the fractional grid
for a prime-order fixed-point-free Leech turn. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Fractional
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {p : ℕ} {g : Aut leechVOA}

theorem unit_phase (hp : p.Prime) (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < p ∧ (F.b i).val ∈ g.twistedEigenspace p (r i)) :
    ∃ i, r i = 1 := by
  have h (i) := And.intro (ph i).1 (ph i).2.1
  obtain ⟨z,tr⟩ := phase_trace F r ph
  have m := equal_mult hp r h tr
  have lp := hp.one_lt
  by_contra! no
  have t := m ⟨0,by omega⟩
  have u : mult r 1 = 0 := by simp [mult,no]
  change (mult r 1 : ℤ) = -z at t
  rw [u] at t
  have count := collect r h (fun _ => (1:ℤ))
  simp [m,show z = 0 by omega,Axis] at count

theorem prime_levels (hp : p.Prime) (per : g^p = 1) (free : FreeCurrents g)
    {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g p M) (el : eligibleFirst T) :
    ∀ w : ℂ, T.weight w ≠ ⊥ ↔ ∃ k : ℕ, w = 1 + ((k:ℂ)+1)/p := by
  obtain ⟨_,a,_,occ,all⟩ := el
  have low : Bottom T ((a:ℂ)/p) := by
    intro v hv
    obtain ⟨d,rfl⟩ := all v hv
    rw [Complex.add_re,show (d:ℂ)/p = ((d:ℝ)/p : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F hp.pos per free
  have eq := balance T hp.pos per G leech_good.2.1 leech_good.2.2 leechVOA_centralCharge r ph low occ
  have aeq := (prime_energy hp G r ph eq).2
  subst a
  obtain ⟨i,hi⟩ := unit_phase hp G r ph
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have val (k : ℕ) : (((p+1+k:ℕ):ℂ)/p) = 1+((k:ℂ)+1)/p := by
    push_cast
    field_simp
    ring
  intro w
  rw [Fractional.spectrum T G r ph hp.pos per leech_good.2.1 leech_good.2.2 leechVOA_centralCharge low occ]
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,val _⟩
  · rintro ⟨k,rfl⟩
    exact ⟨List.replicate k i,by simp [hi,← val]⟩

theorem prime_two (hp : p.Prime) (per : g^p = 1) (free : FreeCurrents g)
    {M : Type} [AddCommGroup M] [Module ℂ M] (T : TwistedModule g p M) (el : eligibleFirst T) :
    T.weight 2 ≠ ⊥ := by
  apply (prime_levels hp per free T el 2).mpr
  refine ⟨p-1,?_⟩
  have nz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one,sub_add_cancel,div_self nz]
  norm_num

#print axioms unit_phase
#print axioms prime_levels
#check prime_levels
#print axioms prime_two
end MonsterRoute.Canonical
