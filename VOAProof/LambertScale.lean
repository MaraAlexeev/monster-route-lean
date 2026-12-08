import ShiftedMoments

/-! Geometric repetitions. After scaling, every repetition is bounded
by a single summable power law, independently of the temperature. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

def zsum (k : ℕ) := ∑' l : ℕ, 1 / ((l:ℝ)+1)^(k+1)
def repeatTerm (b : ℝ) (k p : ℕ) (x : ℝ) (l : ℕ) :=
  moment b k p (((l:ℝ)+1)*x) / ((l:ℝ)+1)^(k+1)

variable {b x : ℝ} {k p : ℕ}

theorem power_sum (hk : 0 < k) : Summable (fun l : ℕ => 1 / ((l:ℝ)+1)^(k+1)) := by
  have t := (Real.summable_one_div_nat_pow.mpr (show 1 < k+1 by omega)).comp_injective
    (show Function.Injective (fun l : ℕ => l+1) from fun _ _ h => Nat.add_right_cancel h)
  simpa [Function.comp_def] using t

theorem dominated (hb : 0 < b) (hk : 0 < k) (le : p ≤ k) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ x : ℝ, 0 < x → ∀ l, ‖repeatTerm b k p x l‖ ≤ f l := by
  obtain ⟨M,hM⟩ := (moment_profile hb le).bound
  refine ⟨_,(power_sum hk).mul_left M,fun x hx l => ?_⟩
  rw [repeatTerm,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < ((l:ℝ)+1)^(k+1)),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (hM _ (by positivity)) (by positivity)

theorem repeat_sum (hb : 0 < b) (hk : 0 < k) (le : p ≤ k) (hx : 0 < x) :
    Summable (repeatTerm b k p x) := by
  obtain ⟨_,summ,bound⟩ := dominated hb hk le
  exact Summable.of_norm_bounded summ (bound x hx)

theorem repeat_limit (hb : 0 < b) (hk : 0 < k) (le : p ≤ k) :
    Tendsto (fun x => ∑' l, repeatTerm b k p x l) (𝓝[>] 0)
      (𝓝 ((if p = k then (k.factorial:ℝ) else 0) * zsum k)) := by
  obtain ⟨_,summ,bound⟩ := dominated hb hk le
  unfold zsum
  rw [← tsum_mul_left]
  apply tendsto_tsum_of_dominated_convergence summ
  · intro l
    have t : Tendsto (fun x : ℝ => ((l:ℝ)+1)*x) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
          (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_mul ((l:ℝ)+1)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos (show 0 < (l:ℝ)+1 by positivity) (show 0 < x from hx)
    rw [← mul_div_assoc,mul_one]
    exact ((moment_profile hb le).start.comp t).div_const _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact bound x hx

#print axioms repeat_limit
end MonsterRoute.Heat
