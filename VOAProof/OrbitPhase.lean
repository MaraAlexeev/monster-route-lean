import TurnEigen

/-! Match the categorical character with the negative numerator
convention of LeanVOA. -/
noncomputable section
namespace MonsterRoute.Channels

theorem phase_index {N : ℕ} (pos : 0 < N) (j : ℕ) (k : ℤ) :
    phase ((k:ℂ)/N) = phase (-(j:ℂ)/N) ↔ (k+j)%(N:ℤ)=0 := by
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [phase_eq,← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨i,t⟩
    refine ⟨-i-1,?_⟩
    have e : (k:ℂ)+j = (N:ℂ)*(-i-1) := by field_simp at t;linear_combination -t
    exact_mod_cast e
  · rintro ⟨i,t⟩
    refine ⟨-i-1,?_⟩
    have e := congrArg (fun x : ℤ => (x:ℂ)) t
    push_cast at e ⊢
    field_simp
    linear_combination -e

theorem phase_integral (p : ℂ) : phase p = 1 ↔ ∃ i : ℤ, p = i := by
  rw [← show phase 0 = 1 by simp [phase],phase_eq]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨-i-1,by push_cast;ring⟩
  · rintro ⟨i,rfl⟩
    exact ⟨-i-1,by push_cast;ring⟩

#print axioms phase_index
end MonsterRoute.Channels
