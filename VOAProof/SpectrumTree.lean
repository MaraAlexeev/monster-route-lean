import PoolCheck

/-! Exhaust the sorted partitions of degree 24 into primitive
blocks. A branch ends when the remaining dimension is zero. -/
namespace MonsterRoute.Canonical.Quartic

def width (d : ℕ) := (residues d).length
def choices (lo left : ℕ) := pool.filter fun d => lo ≤ d && width d ≤ left

def tree : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, left, ds => left == 0 && checkEnergy hint ds
  | fuel+1, lo, left, ds =>
    if left == 0 then checkEnergy hint ds
    else (choices lo left).all fun d => tree fuel d (left-width d) (ds ++ [d])

theorem width_positive {d : ℕ} (p : 1 < d) : 0 < width d := by
  rw [width,residues_size]
  exact Nat.totient_pos.mpr (by omega)

theorem tree_sound (fuel lo : ℕ) (pre rest : List ℕ)
    (sorted : rest.Pairwise (· ≤ ·)) (large : ∀ d ∈ rest, lo ≤ d ∧ 1 < d)
    (small : size rest ≤ 24) (time : size rest ≤ fuel)
    (h : tree fuel lo (size rest) pre = true) :
    checkEnergy hint (pre ++ rest) = true := by
  induction fuel generalizing lo pre rest with
  | zero =>
    cases rest with
    | nil => simpa [tree,size] using h
    | cons d ds =>
      have t := width_positive (large d List.mem_cons_self).2
      change width d + size ds ≤ 0 at time
      omega
  | succ fuel ih =>
    cases rest with
    | nil => simpa [tree,size] using h
    | cons d ds =>
      obtain ⟨bound,pos⟩ := large d List.mem_cons_self
      have eq : size (d::ds) = width d + size ds := rfl
      rw [eq] at small time h
      have t := width_positive pos
      have m : d ∈ pool := in_pool pos (by
        rw [← residues_size]
        change width d ≤ 24
        omega)
      have z : (width d + size ds == 0) = false := by simp; omega
      simp only [tree,z,Bool.false_eq_true,↓reduceIte] at h
      have v := List.all_eq_true.mp h d (by simp [choices,m,bound])
      rw [Nat.add_sub_cancel_left] at v
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sorted
      simpa using ih d (pre ++ [d]) ds b
        (fun x hx => ⟨a x hx,(large x (List.mem_cons_of_mem _ hx)).2⟩)
        (by omega) (by omega) v

#print axioms tree_sound
end MonsterRoute.Canonical.Quartic
