import PositiveTrace
import VOA.Classification.COne.PlusTwistCharacters

/-! The rank-one character table turns the trace of energy into a
faithful test for the conformal and exponential classes on that line. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Classification.COne PlusUnitary PlusCharacterTable PlusSplitting

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

private theorem table_sign (m : ℕ) (hm : 1 ≤ m) (a : ℝ) (i : Label m) :
    0 ≤ (values m a i).1 ∧ ((values m a i).1 = 0 → (values m a i).2.2 = 0) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  rcases i with r|i
  · exact ⟨div_nonneg (sq_nonneg _) (by positivity),fun _ => rfl⟩
  · fin_cases i <;> norm_num [values,exceptional] <;> first | positivity | exact h.ne' | grind

private theorem table_rational (m : ℕ) (a : ℝ) (i : Label m) :
    ∃ q : ℚ, ((values m a i).1 : ℂ) = (q : ℂ) := by
  rcases i with r|i
  · exact ⟨((r.val : ℚ)+1)^2 / (4*m),by simp [values]⟩
  · fin_cases i
    · exact ⟨0,by norm_num [values,exceptional]⟩
    · exact ⟨1,by norm_num [values,exceptional]⟩
    · exact ⟨(m : ℚ)/4,by norm_num [values,exceptional]⟩
    · exact ⟨(m : ℚ)/4,by norm_num [values,exceptional]⟩
    · exact ⟨1/16,by norm_num [values,exceptional]⟩
    · exact ⟨9/16,by norm_num [values,exceptional]⟩
    · exact ⟨1/16,by norm_num [values,exceptional]⟩
    · exact ⟨9/16,by norm_num [values,exceptional]⟩

theorem line_trace {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (m : ℕ) (hm : 1 ≤ m) (hm2 : 2 ≤ m) :
    let V := V2mPlus m hm
    letI := instRingA V
    letI := instAlgebraA V
    ∀ f : VOA.A V →ₐ[ℂ] Module.End ℂ M,
      (∃ q : ℚ, LinearMap.trace ℂ M (f (mk V V.conformalVector)) = (q : ℂ)) ∧
      0 ≤ (LinearMap.trace ℂ M (f (mk V V.conformalVector))).re ∧
      ((LinearMap.trace ℂ M (f (mk V V.conformalVector))).re = 0 →
        f (mk V V.conformalVector) = 0 ∧ f (mk V (EP m hm)) = 0) := by
  classical
  let V := V2mPlus m hm
  let := instRingA V
  let := instAlgebraA V
  intro _ f
  have rows (i : Label m) : ∃ χ : VOA.A V →ₐ[ℂ] ℂ, HasValues m hm i χ := by
    by_cases h : IsUntwisted i
    · exact untwisted_character_exists m hm hm2 i h
    · exact V2mPlus_twistedCharacters m hm hm2 i h
  choose χ spec using rows
  have dim : Module.finrank ℂ (VOA.A V) = m + 7 := V2mPlus_zhu_finrank m hm hm2
  have : FiniteDimensional ℂ (VOA.A V) := Module.finite_of_finrank_pos (by rw [dim]; omega)
  let e := AlgEquiv.ofBijective (characterEvaluation χ)
    (characterEvaluation_bijective χ (characters_injective m hm hm2 χ spec)
      (by rw [card_label m hm,dim]))
  let w := fun i => (values m (twistedScale m) i).1
  have ew : e (mk V V.conformalVector) = fun i => (w i : ℂ) := funext fun i => (spec i).1
  have p := positive_trace (f.comp e.symm.toAlgHom) w
    (fun i => (table_sign m hm _ i).1)
  have apply_e (x) : (f.comp e.symm.toAlgHom) (e x) = f x := by simp
  rw [← ew,apply_e] at p
  have r := rational_trace (f.comp e.symm.toAlgHom) (e (mk V V.conformalVector))
    (by rw [ew]; exact table_rational m _)
  rw [apply_e] at r
  refine ⟨r,p.1,fun h => ⟨?_,?_⟩⟩
  · rw [← apply_e]
    apply p.2 h
    intro i hi
    exact (congrFun ew i).trans ((congrArg Complex.ofReal hi).trans Complex.ofReal_zero)
  · rw [← apply_e]
    apply p.2 h
    intro i hi
    exact (spec i).2.2.trans (by rw [(table_sign m hm _ i).2 hi,Complex.ofReal_zero])

#print axioms line_trace
end MonsterRoute.Canonical.ZhuTest
