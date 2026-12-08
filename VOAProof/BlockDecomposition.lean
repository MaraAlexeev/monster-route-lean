import PrimitiveBlocks

/-! Peel off one whole primitive block of the smallest remaining
order. Equal multiplicities persist after subtraction. The resulting
list is sorted and has total totient 24 for the Leech currents. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

open scoped Classical

def uniform (N : ℕ) (l : Multiset ℕ) :=
  (∀ j ∈ l, 0 < j ∧ j < N) ∧
  ∀ j k, j < N → k < N → periodAt N j = periodAt N k → l.count j = l.count k

def pieces (N : ℕ) (ds : List ℕ) : Multiset ℕ := ds.flatMap (block N)

theorem peel (pn : 0 < N) (l : Multiset ℕ) (u : uniform N l) (j : ℕ) (hj : j ∈ l) :
    let b : Multiset ℕ := block N (periodAt N j)
    b ≤ l ∧ 0 < b.card ∧ uniform N (l-b) := by
  let d := periodAt N j
  let b : Multiset ℕ := block N d
  have div : d ∣ N := period_dvd pn j
  have c (k) : b.count k = if k < N ∧ periodAt N k = d then 1 else 0 := by
    have e : k ∈ b ↔ k < N ∧ periodAt N k = d := mem_block pn div k
    split
    · rename_i h
      have nd : b.Nodup := (block_nodup pn div)
      exact Multiset.count_eq_one_of_mem nd (e.mpr h)
    rename_i h
    exact Multiset.count_eq_zero_of_notMem (mt e.mp h)
  have le : b ≤ l := by
    apply Multiset.le_iff_count.mpr
    intro k
    rw [c]
    split
    · rename_i h
      rw [u.2 k j h.1 (u.1 j hj).2 h.2]
      exact Multiset.count_pos.mpr hj
    exact Nat.zero_le _
  refine ⟨le,Multiset.card_pos_iff_exists_mem.mpr ⟨j,(mem_block pn div j).mpr ⟨(u.1 j hj).2,rfl⟩⟩,
    fun k hk => u.1 k (Multiset.mem_of_le (Multiset.sub_le_self _ _) hk),?_⟩
  intro a k ha hk eq
  change (l-b).count a = (l-b).count k
  rw [Multiset.count_sub,Multiset.count_sub,u.2 a k ha hk eq,c,c,eq]
  simp [ha,hk]

theorem decompose_blocks (pn : 0 < N) (l : Multiset ℕ) (u : uniform N l)
    (lo : ℕ) (lower : ∀ j ∈ l, lo ≤ periodAt N j) :
    ∃ ds : List ℕ, l = pieces N ds ∧ ds.Pairwise (· ≤ ·) ∧
      ∀ d ∈ ds, lo ≤ d ∧ 1 < d ∧ d ∣ N := by
  by_cases non : ∃ d, ∃ j ∈ l, periodAt N j = d
  · obtain ⟨j,hj,e⟩ := Nat.find_spec non
    have least (k) (h : k ∈ l) : periodAt N j ≤ periodAt N k :=
      e.le.trans (Nat.find_min' non ⟨k,h,rfl⟩)
    let b : Multiset ℕ := block N (periodAt N j)
    obtain ⟨le,pos,v⟩ := peel pn l u j hj
    have eq : l-b+b = l := Multiset.sub_add_cancel le
    have small : (l-b).card < l.card := by
      have t := congrArg Multiset.card eq
      rw [Multiset.card_add] at t
      change 0 < b.card at pos
      omega
    obtain ⟨ds,h,p,c⟩ := decompose_blocks pn (l-b) v (periodAt N j)
      (fun k hk => least k (Multiset.mem_of_le (Multiset.sub_le_self _ _) hk))
    refine ⟨periodAt N j :: ds,?_,List.pairwise_cons.mpr ⟨fun d hd => (c d hd).1,p⟩,?_⟩
    · rw [show pieces N (periodAt N j :: ds) = b + pieces N ds by simp [pieces,b],← h,add_comm,eq]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ⟨lower j hj,period_gt pn (u.1 j hj).1 (u.1 j hj).2,period_dvd pn j⟩
    exact ⟨(lower j hj).trans (c d hd).1,(c d hd).2⟩
  have z : l = 0 := by
    by_contra h
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero h
    exact non ⟨_,j,hj,rfl⟩
  exact ⟨[],by simpa [pieces] using z,by simp,by simp⟩
termination_by l.card

#print axioms decompose_blocks
end MonsterRoute.Canonical.Quartic
