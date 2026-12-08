import WholeSpectrum

/-! Integer evaluation of the sums of powers of primitive roots.
The recurrence subtracts the contributions of proper divisors.
The same calculation works for a primitive root and its inverse. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

def proper (d : ℕ) := (List.range d).filter fun b => decide (b ∣ d)
def ram : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel+1, d, k =>
    (if d ∣ k then (d:ℤ) else 0) - ((proper d).map (fun b => ram fuel b k)).sum

def allIndices (N d : ℕ) := (Finset.range N).filter fun j => periodAt N j ∣ d

theorem raw_sum (pn : 0 < N) {d : ℕ} (div : d ∣ N)
    {ξ : ℂ} (pr : IsPrimitiveRoot ξ N) (k : ℕ) :
    ∑ j ∈ allIndices N d, (ξ^j)^k = if d ∣ k then (d:ℂ) else 0 := by
  have pd := Nat.pos_of_dvd_of_pos div pn
  have pos := Nat.div_pos (Nat.le_of_dvd pn div) pd
  have eq := Nat.div_mul_cancel div
  have p := IsPrimitiveRoot.pow pn (primitive pn) eq.symm
  have t := IsPrimitiveRoot.pow pn pr eq.symm
  let _ : NeZero d := ⟨pd.ne'⟩
  have lt (a : ℕ) (ha : a < d) : N/d*a < N :=
    (Nat.mul_lt_mul_of_pos_left ha pos).trans_eq eq
  have e : ∑ a ∈ Finset.range d, ((ξ^(N/d))^k)^a =
      ∑ j ∈ allIndices N d, (ξ^j)^k := by
    apply Finset.sum_bij (fun a _ => N/d*a)
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt a (Finset.mem_range.mp ha)),?_⟩
      apply orderOf_dvd_iff_pow_eq_one.mpr
      rw [pow_mul,← pow_mul,Nat.mul_comm a d,pow_mul,p.pow_eq_one,one_pow]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
    · intro j hj
      obtain ⟨b,c⟩ := Finset.mem_filter.mp hj
      obtain ⟨a,ha,v⟩ := p.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp c)
      rw [← pow_mul] at v
      exact ⟨a,Finset.mem_range.mpr ha,(primitive pn).pow_inj (lt a ha) (Finset.mem_range.mp b) v⟩
    · intro a _
      rw [pow_mul ξ (N/d),← pow_mul,← pow_mul (ξ^(N/d)),Nat.mul_comm k a]
  rw [← e]
  split
  · rename_i h
    simp [(t.pow_eq_one_iff_dvd k).mpr h]
  rename_i h
  rw [geom_sum_eq (mt (t.pow_eq_one_iff_dvd k).mp h),← pow_mul,Nat.mul_comm k d,pow_mul,
    t.pow_eq_one,one_pow,sub_self,zero_div]

theorem split_orders (pn : 0 < N) {d : ℕ} (div : d ∣ N) (f : ℕ → ℂ) :
    ∑ j ∈ allIndices N d, f j =
      ((block N d).map f).sum + ((proper d).map fun b => ((block N b).map f).sum).sum := by
  have pd := Nat.pos_of_dvd_of_pos div pn
  let ds := d :: proper d
  have md (b) : b ∈ ds ↔ b = d ∨ b < d ∧ b ∣ d := by simp [ds,proper]
  have nd : ds.Nodup := List.nodup_cons.mpr
    ⟨by simp [proper],List.nodup_range.filter _⟩
  have maps (j) (hj : j ∈ allIndices N d) : periodAt N j ∈ ds.toFinset := by
    have a := (Finset.mem_filter.mp hj).2
    exact List.mem_toFinset.mpr ((md _).mpr
      ((Nat.le_of_dvd pd a).eq_or_lt.imp_right fun lt => ⟨lt,a⟩))
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  have t : (ds.map fun b => ((block N b).map f).sum).sum =
      ((block N d).map f).sum + ((proper d).map fun b => ((block N b).map f).sum).sum := by
    simp [ds]
  rw [← t,← List.sum_toFinset _ nd]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h : b ∣ d := by
    rcases (md b).mp (List.mem_toFinset.mp hb) with rfl|h
    · exact dvd_rfl
    exact h.2
  rw [← List.sum_toFinset _ (block_nodup pn (h.trans div))]
  congr 1
  ext j
  simp only [allIndices,Finset.mem_filter,Finset.mem_range,List.mem_toFinset,mem_block pn (h.trans div)]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.symm ▸ h⟩,a.2⟩⟩

theorem ram_correct (pn : 0 < N) {ξ : ℂ} (pr : IsPrimitiveRoot ξ N) (k fuel : ℕ)
    {d : ℕ} (div : d ∣ N) (le : d ≤ fuel) :
    ((block N d).map (fun j => (ξ^j)^k)).sum = (ram fuel d k : ℂ) := by
  induction fuel generalizing d with
  | zero => have := Nat.pos_of_dvd_of_pos div pn; omega
  | succ fuel ih =>
    have t := raw_sum pn div pr k
    rw [split_orders pn div] at t
    have e : ((proper d).map (fun b => ((block N b).map (fun j => (ξ^j)^k)).sum)).sum =
        (((proper d).map (fun b => ram fuel b k)).sum : ℤ) := by
      rw [Int.cast_list_sum,List.map_map]
      congr 1
      apply List.map_congr_left
      intro b hb
      simp [proper] at hb
      exact ih (hb.2.trans div) (by omega)
    rw [e] at t
    rw [ram,Int.cast_sub]
    simpa only [apply_ite,Int.cast_natCast,Int.cast_zero] using eq_sub_of_add_eq t

#print axioms ram_correct
end MonsterRoute.Canonical.Quartic
