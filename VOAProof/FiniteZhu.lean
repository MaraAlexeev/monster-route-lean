import ZhuCopies
import VOA.Modularity.C2GradedVanishing
import VOA.Modules.FiniteGenerationProof
import VOA.Modules.ZhuModule

/-! Only positive grades below the C₂ cutoff need to be tested.
The leading term of a Zhu circle product is the C₂ generator.
All the tails still have strictly positive weight. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

theorem lower_terms {p : ℕ} {q : ℤ} {a b : A} (ha : a ∈ V.grading p)
    (hb : b ∈ V.grading q) (nn : 0 ≤ q)
    (smaller : ∀ d : ℤ, 0 < d → d < p+q+1 → V.grading d ≤ O V) :
    V.smul a (-2) b ∈ O V := by
  have h := residue_base_mem_O V ha b
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero,cbz_zero,one_smul,zero_sub] at h
  have t : (∑ j ∈ Finset.range p, cbz (p:ℤ) ((j+1:ℕ):ℤ) •
      V.smul a (((j+1:ℕ):ℤ)-2) b) ∈ O V := by
    refine (O V).sum_mem fun j hj => (O V).smul_mem _ ?_
    have := Finset.mem_range.mp hj
    exact smaller _ (by omega) (by omega) (V.smul_mem_grading ha hb (((j+1:ℕ):ℤ)-2))
  simpa only [add_sub_cancel_left] using (O V).sub_mem h t

theorem of_cutoff (N : ℕ) (cut : ∀ n : ℤ, N ≤ n → V.grading n ≤ O₂ V)
    (test : ∀ n : ℤ, 0 < n → n < N → V.grading n ≤ O V) : Vanishes V := by
  suffices ∀ b : ℕ, ∀ n : ℤ, 0 < n → n < b → V.grading n ≤ O V from
    fun n pos => this (n.toNat+1) n pos (by omega)
  intro b
  induction b with
  | zero => intro n pos lt; omega
  | succ b ih =>
    intro n pos lt x hx
    rcases lt_or_ge n N with low|high
    · exact test n pos low hx
    have g := O₂_inf_grading_le_span_deg V n
      (show x ∈ O₂ V ⊓ V.grading n from ⟨cut n high hx,hx⟩)
    refine Submodule.span_le.mpr ?_ g
    rintro _ ⟨p,q,a,v,ha,hv,d,rfl⟩
    rcases lt_or_ge p 0 with neg|np
    · rw [V.positivity _ neg,Submodule.mem_bot] at ha
      rw [ha,PreVertexAlgebra.smul_zero_left]
      exact (O V).zero_mem
    rcases lt_or_ge q 0 with neg|nq
    · rw [V.positivity _ neg,Submodule.mem_bot] at hv
      rw [hv,PreVertexAlgebra.smul_zero_right]
      exact (O V).zero_mem
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, p = (m:ℤ) := ⟨p.toNat,by omega⟩
    exact lower_terms ha hv nq (fun k hk l => ih k hk (by omega))

theorem finite_test (simple : V.IsSimple) (finite : C2Cofinite V) :
    ∃ N : ℕ, (∀ n : ℤ, N ≤ n → V.grading n ≤ O₂ V) ∧
      ((∀ n : ℤ, 0 < n → n < N → V.grading n ≤ O V) →
        AdmissiblyRational V ∧ Holomorphic V) := by
  obtain ⟨N,h⟩ := exists_grading_le_O₂ V finite
  exact ⟨N,h,fun t => both simple (of_cutoff N h t)⟩

#print axioms finite_test
end MonsterRoute.Canonical.ZhuTest
