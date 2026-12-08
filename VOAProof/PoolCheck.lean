import EnergyHints

namespace MonsterRoute.Canonical.Quartic

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

/-- Stop counting as soon as a block is too large. -/
def enough (d : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | 0, _+1 => false
  | j+1, t+1 => if d.gcd j == 1 then enough d j t else enough d j (t+1)

theorem enough_le (d j t : ℕ) (h : enough d j t = true) :
    t ≤ ((List.range j).filter fun a => d.gcd a == 1).length := by
  induction j generalizing t with
  | zero => cases t <;> simp_all [enough]
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [enough] at h
      rw [List.range_succ,List.filter_append,List.length_append]
      split at h
      · rename_i e
        simpa [e] using Nat.succ_le_succ (ih _ h)
      exact (ih _ h).trans (Nat.le_add_right _ _)

theorem pool_check :
    (List.range 1153).all (fun d => d ≤ 1 || pool.contains d || enough d d 25) = true := by
  decide +kernel

theorem in_pool {d : ℕ} (pos : 1 < d) (small : d.totient ≤ 24) : d ∈ pool := by
  have h := List.all_eq_true.mp pool_check d (List.mem_range.mpr (Nat.lt_succ_of_le (totient_limit small)))
  simp [show ¬ d ≤ 1 by omega] at h
  rcases h with h|h
  · exact h
  have t : 25 ≤ (residues d).length := enough_le d d 25 h
  rw [residues_size] at t
  omega

#print axioms in_pool
end MonsterRoute.Canonical.Quartic
