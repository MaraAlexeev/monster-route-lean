import MixedAdmissible

/-! Every lowest model of the mixed generator has an actual current.
Use the unit eigenangle of the original move, invert doubling among the
angles, and raise in the mixed module. No mixed edge is assumed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {Y : Obj} {n : ℕ} {g h : Aut leechVOA} {e : ExtendsFixed g Y.V}

theorem mixed_unit (pn : 0 < n) (odd : Odd n)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < n ∧ (F.b i).val ∈ g.twistedEigenspace n (r i))
    (unit : ∃ i, r i = 1) :
    ∃ i, (F.b i).val ∈ (g*h).twistedEigenspace (2*n) 1 := by
  have u := uniform_angles pn r (fun i => ⟨(ph i).1,(ph i).2.1⟩)
    (integral_angles F r (fun i => (ph i).2.2))
  obtain ⟨j,hj⟩ := unit
  have m : 1 ∈ angles (doubleResidue n ∘ r) := by
    rw [doubled_angles pn odd r u]
    exact Multiset.mem_map.mpr ⟨j,by simp,hj⟩
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp m
  have d : 2*r i = n+1 := by
    have p := (ph i).1
    change doubleResidue n (r i) = 1 at hi
    unfold doubleResidue at hi
    split at hi <;> omega
  have a := (ph i).2.2
  rw [enlarge_phase pn (by decide : 0 < 2) (rfl : 2*n = 2*n),d,← phase_eq,mem] at a
  have pr := primitive (show 0 < 2*n by omega)
  have half : Fractional.root (2*n)^n = -1 := by
    have q : (Fractional.root (2*n)^n)^2 = 1 := by rw [← pow_mul,mul_comm n 2,pr.pow_eq_one]
    exact (sq_eq_one_iff.mp q).resolve_left (pr.pow_ne_one_of_pos_of_lt pn.ne' (by omega))
  refine ⟨i,?_⟩
  rw [← phase_eq,mem,Aut.mul_apply,neg _ (F.b i).property,map_neg,a,pow_succ,half,neg_one_mul,neg_smul,neg_neg,pow_one]

theorem mixed_current (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (per : (g*h)^(2*n) = 1) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (s : Sample (g*h) (2*n)) : s.twist.weight 1 ≠ ⊥ := by
  have pn := lt_trans zero_lt_one cy.1
  obtain ⟨F,r,a,ph,_,b,_,bound,_⟩ := leech_spectrum cy quiet
  obtain ⟨gt,_,_,_,unit⟩ := bounds cy quiet F r ph b
  obtain ⟨i,one⟩ := mixed_unit pn odd neg F r ph unit
  let k := 3*n-a
  have eq : s.w = (k:ℂ)/(2*n:ℕ) := by
    rw [mixed_weight pn odd per neg F r ph b s]
    unfold k
    rw [Nat.cast_sub (by omega : a ≤ 3*n)]
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
    push_cast
    field_simp
  have lo := s.low
  have live : s.twist.weight s.w ≠ ⊥ := fun h => s.ne (h.le s.mem)
  rw [eq] at lo live
  have occ (l : ℕ) : k ≤ l → s.twist.weight ((l:ℂ)/(2*n:ℕ)) ≠ ⊥ := by
    intro le
    induction l, le using Nat.le_induction with
    | base => exact live
    | succ l _ ih =>
      exact raise s.twist F (by omega) per i (by decide : 0 < 1) one lo ih
  have t := occ (2*n) (by unfold k; omega)
  rwa [div_self (show ((2*n:ℕ):ℂ) ≠ 0 by exact_mod_cast (by omega : 2*n ≠ 0))] at t

#print axioms mixed_unit
#print axioms mixed_current
end MonsterRoute.Canonical.Quartic
