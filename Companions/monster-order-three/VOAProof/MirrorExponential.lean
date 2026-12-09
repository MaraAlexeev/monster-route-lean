import ChargeSymmetry

/-! Exponentiate the zero mode commutator on an ordinary module.
This uses the same finite Pascal and triangle lemmas as the state-space
proof in LeanVOA's Core.Automorphism. Only pointwise nilpotence is needed. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module Finset
set_option maxHeartbeats 1800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]

theorem flow (D : End ℂ A) (E : End ℂ M) (d : IsLocNilp D) (e : IsLocNilp E)
    (P : A →ₗ[ℂ] End ℂ M) (law : ∀ a v, E (P a v) = P (D a) v + P a (E v))
    (a : A) (v : M) : expFun e (P a v) = P (expFun d a) (expFun e v) := by
  have power (k : ℕ) : (E^k) (P a v) =
      ∑ i ∈ range (k+1), (k.choose i : ℂ) • P ((D^i) a) ((E^(k-i)) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ'_apply,ih,map_sum,← pascal_resum k
        (fun i => P ((D^i) a) ((E^(k+1-i)) v)),← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [map_smul,law,smul_add,pow_succ'_apply D,show k+1-(i+1) = k-i by omega,
          show k+1-i = k-i+1 by omega,pow_succ'_apply E (k-i)]
  obtain ⟨r,hr⟩ := d a
  obtain ⟨s,hs⟩ := e v
  obtain ⟨t,ht⟩ := e (P a v)
  let N := r+s+t
  rw [expFun_eq_expSum e (pow_apply_eq_zero_of_le ht (by unfold N;omega : t ≤ N)),
      expFun_eq_expSum d (pow_apply_eq_zero_of_le hr (by unfold N;omega : r ≤ N)),
      expFun_eq_expSum e (pow_apply_eq_zero_of_le hs (by unfold N;omega : s ≤ N))]
  let G := fun ij : ℕ × ℕ => (((ij.1.factorial:ℂ)⁻¹) * (ij.2.factorial:ℂ)⁻¹) •
    P ((D^ij.1) a) ((E^ij.2) v)
  trans ∑ k ∈ range N, ∑ ij ∈ antidiagonal k, G ij
  · refine sum_congr rfl fun k _ => ?_
    rw [power,smul_sum,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_smul,fact_choose _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [tri_reindex]
  trans ∑ ij ∈ range N ×ˢ range N, G ij
  · apply sum_subset (filter_subset _ _)
    intro ij hin off
    have h : N ≤ ij.1+ij.2 := le_of_not_gt fun lt => off (mem_filter.mpr ⟨hin,lt⟩)
    unfold G
    by_cases b : r ≤ ij.1
    · rw [pow_apply_eq_zero_of_le hr b,map_zero,LinearMap.zero_apply,smul_zero]
    rw [pow_apply_eq_zero_of_le hs (by unfold N at h;omega : s ≤ ij.2),map_zero,smul_zero]
  rw [sum_product]
  simp only [expSum,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_sum,smul_smul,G]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm]

#print axioms flow
end MonsterRoute.Reflection.Single
end
