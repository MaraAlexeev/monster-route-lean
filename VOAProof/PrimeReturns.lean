import ReturnPeriod

/-! For a prime power, faithful action on the Leech currents
requires at least one primitive phase. Thus finite tests on the
original symmetry and its generators detect the return exactly. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic Heat
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {N : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

def generator_current (g : Aut V) (N : ℕ) : Prop :=
  ∃ i, 0 < i ∧ i < N ∧ i.Coprime N ∧ reads_current (g^i) N

theorem generator_return {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y)
    (cy : Cyclic N e) (test : generator_current a N) : point Y = leechPoint := by
  obtain ⟨i,_,_,cop,h⟩ := test
  exact (return_iff hy cy).mpr (generator_sufficient moon_good cy cop h)

theorem prime_power_return {a : Aut VnatVOA} {e : ExtendsFixed a Y.V} (hy : Good Y)
    (cy : Cyclic N e) {p k : ℕ} (prime : p.Prime) (order : N = p^(k+1)) :
    point Y = leechPoint ↔ generator_current a N := by
  refine ⟨fun back => ?_,generator_return hy cy⟩
  by_contra bad
  have t := return_period cy back (p^k) (by
    intro i hi lt test
    have dvd : p ∣ i := by
      by_contra no
      exact bad ⟨i,hi,lt,by rw [order]; exact prime.coprime_pow_of_not_dvd no,test⟩
    rw [order,pow_succ']
    exact mul_dvd_mul dvd (dvd_refl _))
  have pos : 0 < p^k := pow_pos prime.pos k
  have le := Nat.le_of_dvd pos t
  rw [order,pow_succ] at le
  exact (not_lt_of_ge le) (by simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt pos)

def CurrentCases : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
    generator_current g (orderOf g) ∨ ∃ s : Sample g (orderOf g), CircleFields s

theorem reference_of_currents (h : CurrentCases) : OneReference := by
  intro g b off real
  rcases h g b off real with t|⟨s,c⟩
  · obtain ⟨Y,hy,e,cy⟩ := real
    obtain ⟨s,u⟩ := first_sample (Y := Y) cy
    exact ⟨s,Or.inl ((fits_iff hy leech_good u).mpr (generator_return hy cy t))⟩
  exact ⟨s,Or.inr c⟩

theorem full_of_currents {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications) (m : CurrentCases) : Goal G :=
  full_of_one iso l (reference_of_currents m)

#print axioms prime_power_return
#check prime_power_return
#print axioms full_of_currents
#check full_of_currents
end MonsterRoute.Canonical
