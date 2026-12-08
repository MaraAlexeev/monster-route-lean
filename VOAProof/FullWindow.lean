import CircleWindow

/-! Above the C₂ cutoff, subtracting a Zhu circle lowers the ordinary
weight. This closes an arbitrarily large window under the presentation. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem climb (D : ℕ) {d : ℤ} (le : d ≤ D) (cof : V.grading d ≤ O₂ V)
    (prev : gradeLE V (d-1) ≤ circles V D) : V.grading d ≤ circles V D := by
  have inc : Submodule.span ℂ (O₂homGenDeg V d) ≤ circles V D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,u,v,hu,hv,rfl,rfl⟩
    by_cases bad : q < 0
    · rw [V.positivity _ bad,Submodule.mem_bot] at hv
      rw [hv,PreVertexAlgebra.smul_zero_right]
      exact Submodule.zero_mem _
    rcases lt_trichotomy p 0 with neg|rfl|pos
    · rw [V.positivity _ neg,Submodule.mem_bot] at hu
      rw [hu,PreVertexAlgebra.smul_zero_left]
      exact Submodule.zero_mem _
    · rw [V.vacuum_grade,Submodule.mem_span_singleton] at hu
      obtain ⟨c,rfl⟩ := hu
      rw [PreVertexAlgebra.smul_smul_left,PreVertexAlgebra.smul_vacuum_left,
        ite_eq_right (by decide),smul_zero]
      exact Submodule.zero_mem _
    have h : Pres V p.toNat u v 0 ∈ circles V D :=
      Submodule.subset_span (Or.inr ⟨p.toNat,q,u,v,by omega,by omega,by omega,
        by rwa [Int.toNat_of_nonneg pos.le],hv,rfl⟩)
    unfold Pres at h
    rw [Finset.sum_range_succ'] at h
    have small : (∑ i ∈ range (p.toNat+0),
        cbz ((p.toNat:ℤ)+↑(0:ℕ)) (↑(i+1:ℕ)) • V.smul u (↑(i+1:ℕ)-2-↑(0:ℕ)) v)
        ∈ circles V D := by
      apply prev
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact mem_gradeLE_of_mem_grading V (by omega)
        (V.smul_mem_grading hu hv (↑(i+1:ℕ)-2-↑(0:ℕ)))
    simpa [cbz_zero] using (circles V D).sub_mem h small
  exact fun _ hx => inc (O₂_inf_grading_le_span_deg V d ⟨cof hx,hx⟩)

theorem full_window (cof : C2Cofinite V) (van : ∀ p : ℤ, 0 < p → V.grading p ≤ O V)
    (B : ℕ) : ∃ D : ℕ, B ≤ D ∧ gradeLE V D ≤ circles V D := by
  obtain ⟨n,cut⟩ := exists_grading_le_O₂ V cof
  obtain ⟨w,base⟩ := low_window V van n
  let D := max w B
  have h : ∀ m : ℕ, (m:ℤ)-1 ≤ D → gradeLE V ((m:ℤ)-1) ≤ circles V D := by
    intro m
    induction m with
    | zero => intro; rw [gradeLE_eq_bot V (by norm_num)]; exact bot_le
    | succ m ih =>
      intro le
      rw [show ((m+1:ℕ):ℤ)-1 = m by omega]
      by_cases small : (m:ℤ) < n
      · exact (gradeLE_mono V (by omega)).trans (base.trans (monotone_circles V (le_max_left _ _)))
      have prev := ih (by omega)
      rw [gradeLE_split]
      exact sup_le (climb V D (by omega) (cut m (by omega)) prev) prev
  refine ⟨D,le_max_right _ _,?_⟩
  simpa using h (D+1) (by omega)

#print axioms full_window
end MonsterRoute.Heat
