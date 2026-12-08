import LambertScale

/-! The shifted Lambert moment, including the borderline first moment.
No uniform estimate in the shift is required. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

def term (b : ℝ) (p : ℕ) (x : ℝ) (n l : ℕ) :=
  ((n:ℝ)+b)^p * Real.exp (-(((n:ℝ)+b)*x*((l:ℝ)+1)))

def lambert (b : ℝ) (p : ℕ) (x : ℝ) := ∑' n, ∑' l, term b p x n l
variable {b x : ℝ} {k p : ℕ}

theorem one_repeat (hx : 0 < x) (b : ℝ) (k p l : ℕ) :
    HasSum (fun n => x^(k+1) * term b p x n l) (repeatTerm b k p x l) := by
  have t := (moment_sum (x := ((l:ℝ)+1)*x) (by positivity) b k p).div_const (((l:ℝ)+1)^(k+1))
  refine t.congr_fun (fun n => ?_)
  unfold term
  rw [show ((n:ℝ)+b)*(((l:ℝ)+1)*x) = ((n:ℝ)+b)*x*((l:ℝ)+1) by ring,mul_pow]
  field_simp

theorem double_sum (hb : 0 < b) (hx : 0 < x) (hk : 0 < k) (le : p ≤ k) :
    Summable (Function.uncurry (fun l n => x^(k+1) * term b p x n l)) := by
  apply (summable_prod_of_nonneg ?_).mpr
  · exact ⟨fun l => (one_repeat hx b k p l).summable,
      (repeat_sum hb hk le hx).congr (fun l => (one_repeat hx b k p l).tsum_eq.symm)⟩
  rintro ⟨l,n⟩
  change 0 ≤ x^(k+1) * term b p x n l
  unfold term
  positivity

theorem term_sum (hb : 0 < b) (hx : 0 < x) (p : ℕ) :
    Summable (Function.uncurry (term b p x)) := by
  have h := (double_sum hb hx (show 0 < p+1 by omega) (by omega : p ≤ p+1)).prod_symm
  refine (h.div_const (x^(p+1+1))).congr (fun z => ?_)
  change x^(p+1+1) * term b p x z.1 z.2 / x^(p+1+1) = _
  rw [mul_div_cancel_left₀ _ (by positivity)]
  rfl

theorem lambert_limit (hb : 0 < b) (hk : 0 < k) (le : p ≤ k) :
    Tendsto (fun x => x^(k+1) * lambert b p x) (𝓝[>] 0)
      (𝓝 ((if p = k then (k.factorial:ℝ) else 0) * zsum k)) := by
  apply (repeat_limit hb hk le).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have pos : 0 < x := hx
  unfold lambert
  simp only [← tsum_mul_left]
  rw [(double_sum hb pos hk le).tsum_comm]
  exact tsum_congr (fun l => (one_repeat pos b k p l).tsum_eq.symm)

#print axioms term_sum
#print axioms lambert_limit
end MonsterRoute.Heat
