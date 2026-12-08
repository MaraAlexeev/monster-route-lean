import AngleMultiplicity
import TotientLimit

/-! At denominator N the primitive dth roots have exactly the
indices (N/d)j with j coprime to d. These blocks have no repeats. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

def residues (d : ℕ) := (List.range d).filter fun j => d.gcd j == 1
def block (N d : ℕ) := (residues d).map fun j => N/d*j
def periodAt (N j : ℕ) := orderOf (Fractional.root N ^ j)

theorem mem_residues {d j : ℕ} : j ∈ residues d ↔ j < d ∧ d.Coprime j := by
  simp [residues,Nat.Coprime]

theorem residues_size (d : ℕ) : (residues d).length = d.totient := by
  have nd : (residues d).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd,Nat.totient_eq_card_coprime]
  congr 1
  ext j
  simp [mem_residues]

theorem block_size (N d : ℕ) : (block N d).length = d.totient := by
  simp [block,residues_size]

theorem block_nodup (pn : 0 < N) {d : ℕ} (div : d ∣ N) : (block N d).Nodup := by
  have pos := Nat.div_pos (Nat.le_of_dvd pn div) (Nat.pos_of_dvd_of_pos div pn)
  exact (List.nodup_range.filter _).map (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h)

theorem mem_block (pn : 0 < N) {d : ℕ} (div : d ∣ N) (j : ℕ) :
    j ∈ block N d ↔ j < N ∧ periodAt N j = d := by
  have pd := Nat.pos_of_dvd_of_pos div pn
  have pos := Nat.div_pos (Nat.le_of_dvd pn div) pd
  have eq := Nat.div_mul_cancel div
  have pr := IsPrimitiveRoot.pow pn (primitive pn) eq.symm
  have lt (a : ℕ) (ha : a < d) : N/d*a < N :=
    (Nat.mul_lt_mul_of_pos_left ha pos).trans_eq eq
  rw [block,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,c⟩ := mem_residues.mp ha
    rw [periodAt,pow_mul]
    exact ⟨lt a b,(pr.pow_of_coprime _ c.symm).eq_orderOf.symm⟩
  rintro ⟨hj,h⟩
  have p : IsPrimitiveRoot (Fractional.root N ^ j) d := by
    rw [← h]; exact IsPrimitiveRoot.orderOf _
  let _ : NeZero d := ⟨pd.ne'⟩
  obtain ⟨a,ha,e⟩ := pr.eq_pow_of_pow_eq_one p.pow_eq_one
  have t := (pr.pow_iff_coprime pd a).mp (e.symm ▸ p)
  rw [← pow_mul] at e
  exact ⟨a,mem_residues.mpr ⟨ha,t.symm⟩,(primitive pn).pow_inj (lt a ha) hj e⟩

theorem period_dvd (pn : 0 < N) (j : ℕ) : periodAt N j ∣ N := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← pow_mul,Nat.mul_comm,pow_mul,(primitive pn).pow_eq_one,one_pow]

theorem period_gt (pn : 0 < N) {j : ℕ} (hj : 0 < j) (lt : j < N) : 1 < periodAt N j := by
  have pos := Nat.pos_of_dvd_of_pos (period_dvd pn j) pn
  by_contra! h
  have t := orderOf_eq_one_iff.mp (show orderOf (Fractional.root N ^ j) = 1 by
    change periodAt N j = 1; omega)
  exact (Nat.not_dvd_of_pos_of_lt hj lt) (((primitive pn).pow_eq_one_iff_dvd _).mp t)

#print axioms mem_block
#print axioms block_size
end MonsterRoute.Canonical.Quartic
