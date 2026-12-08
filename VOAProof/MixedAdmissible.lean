import MixedHalf

/-! Verify the source hypotheses of the ordinary cyclic orbifold theorem
for the mixed turn at every odd order. Odd powers have no fixed currents.
Even powers can have fixed currents, but their modules descend to powers
of the given positive move, whose lowest weights are part of the data. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {n : ℕ}

/-- Positivity and type zero, stated for any irreducible lowest model.
Constructing the twisted modules is left to the orbifold theorem. -/
def AdmissibleTurn (X : Obj) (t : Aut X.V) (N : ℕ) : Prop :=
  1 < N ∧ orderOf t = N ∧
  (∀ i : ℕ, 0 < i → i < N → ∀ s : Sample (t^i) N, 0 < s.w.re) ∧
  ∀ s : Sample t N, ∃ k : ℕ, s.w = (k:ℂ)/N

theorem sector_positive {g : Aut X.V} (hx : Good X) (pn : 0 < n)
    (pg : g^n = 1) {e : ExtendsFixed g Y.V} {z : Aut Y.V} {a : ℂ} {i : ℕ}
    (sec : Sector n i e z a) (s : Sample (g^i) (2*n)) : 0 < s.w.re := by
  have per : (g^i)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,pg,one_pow]
  let t : Sample (g^i) n := {
    carrier := s.carrier
    twist := shrink s.twist pn (by decide : 0 < 2) rfl
    simple := shrink_simple s.twist pn (by decide : 0 < 2) rfl per s.simple
    w := s.w, low := s.low, x := s.x, mem := s.mem, ne := s.ne }
  obtain ⟨M,ad,mo,T,p,ir,⟨k,pk,live,all⟩,_⟩ := sec
  have low : Bottom T ((k:ℂ)/n) := by
    intro v hv
    obtain ⟨r,rfl⟩ := all v hv
    rw [Complex.add_re,show (r:ℂ)/n = ((r:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx',nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let u : Sample (g^i) n := {
    carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx', ne := nx }
  obtain ⟨f,hf⟩ := one_twist hx pn per t u
  have m : f t.x ∈ u.twist.weight t.w := by
    rw [weight_iff,← hf,t.twist.L0_weight _ _ t.mem,map_smul]
  have ne : f t.x ≠ 0 := fun e => t.ne (f.injective (e.trans (map_zero f).symm))
  have le := u.low t.w (fun e => ne (e.le m))
  apply lt_of_lt_of_le _ le
  change 0 < ((k:ℂ)/n).re
  rw [show (k:ℂ)/n = ((k:ℝ)/n : ℝ) by push_cast; rfl,Complex.ofReal_re]
  positivity

namespace Quartic
variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V}

theorem free_positive (pn : 0 < n) (per : g^n = 1) (free : FreeCurrents g)
    (s : Sample g n) : 0 < s.w.re := by
  obtain ⟨F⟩ := leech_frame
  obtain ⟨G,r,ph⟩ := eigenframe F pn per free
  have en := energy_formula s.twist G pn per leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge r ph s.low (fun q => s.ne (q.le s.mem))
  let w : ℝ := (∑ i, (r i:ℝ)*(n-r i))/(4*n^2)
  have eq : s.w = (w:ℂ) := en.trans (by unfold w; push_cast; rfl)
  rw [eq,Complex.ofReal_re]
  apply div_pos _ (by positivity)
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact mul_pos (by exact_mod_cast (ph i).1) (sub_pos.mpr (by exact_mod_cast (ph i).2.1))

theorem mixed_admissible (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    AdmissibleTurn (pack leechVOA) (g*h) (2*n) := by
  have hn := cy.1
  have pn := lt_trans zero_lt_one hn
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have ord : orderOf (g*h) = 2*n := by
    rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [cy.2.1,oh]; exact odd.coprime_two_right),
      cy.2.1,oh,mul_comm]
  have per : (g*h)^(2*n) = 1 := by rw [← ord,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  refine ⟨by omega,ord,?_,?_⟩
  · intro i pi lt
    change ∀ s : Sample ((g*h)^i) (2*n), 0 < s.w.re
    rcases Nat.even_or_odd i with even | oi
    · have hi : h^i = 1 := by
        obtain ⟨m,hm⟩ := even
        rw [hm,← two_mul,pow_mul,ph,one_pow]
      have ni : i%n ≠ 0 := by
        intro zero
        have eq := Nat.mod_add_div i n
        have k : i/n < 2 := (Nat.div_lt_iff_lt_mul pn).mpr lt
        have one : i/n = 1 := by
          have split : ∀ b : ℕ, b < 2 → b = 0 ∨ b = 1 := by omega
          rcases split _ k with h|h
          · rw [h,mul_zero] at eq
            omega
          exact h
        rw [one,mul_one] at eq
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := even
        omega
      rw [comm.mul_pow,hi,mul_one,pow_eq_pow_mod i pg]
      obtain ⟨z,a,_,_,_,sec⟩ := cy.2.2
      exact sector_positive leech_good pn pg (sec _ (Nat.pos_of_ne_zero ni) (Nat.mod_lt _ pn))
    · apply free_positive (by omega) (by rw [← pow_mul,mul_comm,pow_mul,per,one_pow])
      intro x hx held
      have p := aut_fixed_power held n
      rw [← pow_mul,mul_comm,pow_mul,hh] at p
      obtain ⟨k,hk⟩ := oi
      rw [hk,pow_succ,pow_mul,ph,one_pow,one_mul,neg x hx] at p
      exact neg_fixed_zero x p
  · intro s
    obtain ⟨F,r,k,ph,_,b,_,bound,_⟩ := leech_spectrum cy quiet
    have le : k ≤ 3*n := by omega
    refine ⟨3*n-k,?_⟩
    rw [mixed_weight pn odd per neg F r ph b s,Nat.cast_sub le]
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    push_cast
    field_simp

#print axioms mixed_admissible
end Quartic
end MonsterRoute.Canonical
