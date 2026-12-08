import FrameEnergySum
import WholeSpectrum
import PrimeEnergy

/-! Multiplying an odd-order Leech turn by a commuting inversion changes
the ground weight from w to (3-w)/2. Doubling permutes the multiset of
angles because the lattice action has integral traces. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {g h : Aut leechVOA}

def doubleResidue (n j : ℕ) := if 2*j < n then 2*j else 2*j-n
def halfShiftResidue (n j : ℕ) := if 2*j < n then 2*j+n else 2*j-n

private theorem doubled_period (pn : 0 < n) (odd : Odd n) (j : ℕ) :
    periodAt n (doubleResidue n j) = periodAt n j := by
  have e : Fractional.root n ^ doubleResidue n j = (Fractional.root n ^ j)^2 := by
    rw [← pow_mul,mul_comm j 2]
    unfold doubleResidue
    split
    · rfl
    · rename_i ge
      conv_rhs => rw [← Nat.sub_add_cancel (le_of_not_gt ge)]
      rw [pow_add,(primitive pn).pow_eq_one,mul_one]
  unfold periodAt
  rw [e]
  exact (odd.coprime_two_right.coprime_dvd_left (period_dvd pn j)).orderOf_pow

theorem doubled_angles (pn : 0 < n) (odd : Odd n) (r : Axis → ℕ)
    (u : uniform n (angles r)) : angles (doubleResidue n ∘ r) = angles r := by
  have p (i) := u.1 (r i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨a,ha⟩ := id odd
  apply Multiset.ext.mpr
  intro k
  by_cases lt : k < n
  · have sur : ∃ j < n, doubleResidue n j = k := by
      by_cases e : k % 2 = 0
      · exact ⟨k/2,by omega,by unfold doubleResidue; split <;> omega⟩
      · exact ⟨(k+n)/2,by omega,by unfold doubleResidue; split <;> omega⟩
    obtain ⟨j,hj,rfl⟩ := sur
    rw [u.2 _ j lt hj (doubled_period pn odd j)]
    rw [angles,angles,Multiset.count_map,Multiset.count_map,← Finset.filter_val,← Finset.filter_val]
    have eq (i) : (doubleResidue n ∘ r) i = doubleResidue n j ↔ r i = j := by
      have := p i
      simp only [Function.comp_apply,doubleResidue]
      split <;> split <;> omega
    simp only [eq,eq_comm (a := doubleResidue n j),eq_comm (a := j)]
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun m => lt (u.1 k m).2
    · intro m
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp m
      have := p i
      simp only [Function.comp_apply,doubleResidue] at lt
      split at lt <;> omega

private theorem cost_flip {j : ℕ} :
    cost (2*n) (halfShiftResidue n j) = (n:ℂ)^2 + 2 * cost n (doubleResidue n j) - 4 * cost n j := by
  unfold cost halfShiftResidue doubleResidue
  split
  · push_cast; ring
  · rename_i ge
    rw [Nat.cast_sub (le_of_not_gt ge)]
    push_cast
    ring

theorem flipped_sum (pn : 0 < n) (odd : Odd n) (r : Axis → ℕ)
    (u : uniform n (angles r)) :
    (∑ i, cost (2*n) (halfShiftResidue n (r i))) = 24*(n:ℂ)^2 - 2*∑ i, cost n (r i) := by
  have dbl := congrArg (fun l : Multiset ℕ => (l.map (cost n)).sum) (doubled_angles pn odd r u)
  simp only [angles,Multiset.map_map,Finset.sum_map_val,Function.comp_apply] at dbl
  have t (i) := cost_flip (n := n) (j := r i)
  simp_rw [t]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,dbl,
    Finset.sum_const,Finset.card_univ]
  simp only [Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem flip_root (pn : 0 < n) {j : ℕ} :
    Fractional.root (2*n) ^ halfShiftResidue n j = -(Fractional.root n ^ j) := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  have two : Fractional.root (2*n)^2 = Fractional.root n := by
    rw [Fractional.root,Fractional.root,← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  have pr := primitive (show 0 < 2*n by omega)
  have half : Fractional.root (2*n)^n = -1 := by
    have q : (Fractional.root (2*n)^n)^2 = 1 := by rw [← pow_mul,mul_comm n 2,pr.pow_eq_one]
    exact (sq_eq_one_iff.mp q).resolve_left (pr.pow_ne_one_of_pos_of_lt pn.ne' (by omega))
  unfold halfShiftResidue
  split
  · rw [pow_add,pow_mul,two,half,mul_neg_one]
  · rename_i ge
    have e := congrArg (fun k : ℕ => Fractional.root (2*n)^k) (Nat.sub_add_cancel (le_of_not_gt ge))
    rw [pow_add,half,mul_neg_one,pow_mul,two] at e
    rw [← e,neg_neg]

theorem mixed_weight (pn : 0 < n) (odd : Odd n) (per : (g*h)^(2*n) = 1)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (F : Frame leechVOA) (r : Axis → ℕ)
    (ph : ∀ i, 0 < r i ∧ r i < n ∧ (F.b i).val ∈ g.twistedEigenspace n (r i))
    {a : ℕ} (b : Balance n a r) (s : Sample (g*h) (2*n)) :
    s.w = (3-(a:ℂ)/n)/2 := by
  have u := uniform_angles pn r (fun i => ⟨(ph i).1,(ph i).2.1⟩)
    (integral_angles F r (fun i => (ph i).2.2))
  have mix (i) : 0 < halfShiftResidue n (r i) ∧ halfShiftResidue n (r i) < 2*n ∧
      (F.b i).val ∈ (g*h).twistedEigenspace (2*n) (halfShiftResidue n (r i)) := by
    have p := (ph i).1
    have q := (ph i).2.1
    have o := odd
    obtain ⟨k,eq⟩ := o
    refine ⟨by unfold halfShiftResidue; split <;> omega,by unfold halfShiftResidue; split <;> omega,?_⟩
    have t := (ph i).2.2
    rw [← phase_eq,mem] at t ⊢
    rw [Aut.mul_apply,neg _ (F.b i).property,map_neg,t,flip_root pn,neg_smul]
  have en := energy_formula s.twist F (by omega) per leech_good.2.1 leech_good.2.2
    leechVOA_centralCharge (halfShiftResidue n ∘ r) mix s.low (fun e => s.ne (e.le s.mem))
  change s.w = (∑ i, cost (2*n) (halfShiftResidue n (r i))) / (4*((2*n:ℕ):ℂ)^2) at en
  have bal : 4*(n:ℂ)*a = ∑ i, cost n (r i) := by
    unfold Balance at b
    unfold cost
    exact_mod_cast b
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  rw [en,flipped_sum pn odd r u,← bal,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem prime_mixed_weight {Y : Obj} {e : ExtendsFixed g Y.V}
    (quiet : Y.quiet) (cy : Cyclic n e) (prime : n.Prime) (odd : Odd n)
    (per : (g*h)^(2*n) = 1) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (s : Sample (g*h) (2*n)) : s.w = 1 - 1/((2*n:ℕ):ℂ) := by
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy quiet
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast prime.ne_zero
  rw [mixed_weight prime.pos odd per neg F r ph b s,(prime_energy prime F r ph b).2]
  push_cast
  field_simp
  ring

#print axioms mixed_weight
#print axioms prime_mixed_weight
end MonsterRoute.Canonical.Quartic
