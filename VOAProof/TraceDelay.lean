import RepeatSeries

/-! Telescope the difference of two traces along an arithmetic
progression. All repeats beyond the bottom vanish. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries

theorem rewind {d : ℕ} (hd : 0 < d) (f : ℤ → ℂ) (zero : ∀ i < (d:ℤ), f i = 0) (k : ℕ) :
    (∑ l ∈ range k, if d*(l+1) ≤ k then
      f ((↑(k-d*(l+1) : ℕ) : ℤ)+d) - f (↑(k-d*(l+1) : ℕ) : ℤ) else 0) = f k := by
  let h := fun l : ℕ => f ((k:ℤ) - d*l)
  have step (l : ℕ) :
      (if d*(l+1) ≤ k then
        f ((↑(k-d*(l+1) : ℕ) : ℤ)+d) - f (↑(k-d*(l+1) : ℕ) : ℤ) else 0) =
        h l - h (l+1) := by
    unfold h
    split
    · rename_i e
      rw [Nat.cast_sub e]
      push_cast
      rw [show (k:ℤ)-d*((l:ℤ)+1)+d = k-d*l by ring]
    · rename_i e
      have t : (k:ℤ) < d*((l:ℤ)+1) := by exact_mod_cast lt_of_not_ge e
      rw [zero _ (show (k:ℤ)-d*l < d by
            rw [mul_add,mul_one] at t
            omega),zero _ (by push_cast; omega),sub_self]
  simp_rw [step]
  rw [Finset.sum_range_sub',show h k = 0 from ?_,sub_zero]
  · simp [h]
  · apply zero
    have le : (k:ℤ) ≤ d*k := by exact_mod_cast Nat.le_mul_of_pos_left k hd
    omega

/-- A common finite list of series gives all the differences. Sum them
with their repeated delays to recover the first trace on each progression. -/
theorem recover {d : ℕ → ℕ} (hd : ∀ i, i < d i) (K : ℕ)
    (a : ℕ → ℕ → ℂ) (w : ℕ → Series) (f : ℕ → ℤ → ℂ)
    (zero : ∀ i z, z < (d i:ℤ) → f i z = 0)
    (diff : ∀ i k, f i ((k:ℕ) + (d i:ℤ)) - f i k =
      ∑ m ∈ range K, a m i * coeff k (w m)) (k : ℕ) :
    coeff k (∑ m ∈ range K, repeats d (a m) * w m) =
      ∑ i ∈ range k, f i k := by
  rw [map_sum]
  simp_rw [coeff_convolution hd,box,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm,← rewind (d := d i) (by have := hd i; omega) (f i) (zero i)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases e : delay d (i,l) ≤ k
  · simp only [ite_eq_left e,ite_eq_left (show d i*(l+1) ≤ k from e)]
    exact (diff i _).symm
  · simp only [ite_eq_right e,ite_eq_right (show ¬ d i*(l+1) ≤ k from e),sum_const_zero]

#print axioms recover
end MonsterRoute.Heat
