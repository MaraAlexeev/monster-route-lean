import FiniteZhu

/-! A one-dimensional Zhu algebra is precisely the vanishing
condition here. Test on the vacuum to distinguish its class. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

private theorem vacuum_bottom (V : VertexOperatorAlgebra A) :
    V.vacuum ∈ Omega (adjointWeakModule V) := by
  intro k u hu i le
  rcases lt_or_ge k 0 with neg|nn
  · rw [V.positivity _ neg,Submodule.mem_bot] at hu
    simp [hu]
  exact (V.creation u).2 i (by omega)

private theorem vacuum_action (V : VertexOperatorAlgebra A) :
    oLevW (adjointWeakModule V) 0 V.vacuum V.vacuum = V.vacuum := by
  rw [oLevW_homogeneous _ _ V.vacuum_mem]
  exact (V.creation V.vacuum).1

theorem dimension_iff (nz : V.vacuum ≠ 0) :
    finrank ℂ (VOA.A V) = 1 ↔ Vanishes V := by
  let q := (O V).mkQ
  have ne : q V.vacuum ≠ 0 := by
    intro z
    have m : V.vacuum ∈ O V := by simpa [q] using z
    exact nz ((vacuum_action V).symm.trans
      (O_annihilates_Omega (adjointWeakModule V) m (vacuum_bottom V)))
  rw [finrank_eq_one_iff_of_nonzero' (q V.vacuum) ne]
  constructor
  · intro h k pos x hx
    obtain ⟨c,hc⟩ := h (q x)
    have m : c • V.vacuum - x ∈ O V := by
      have : q (c • V.vacuum - x) = 0 := by rw [map_sub,map_smul,hc,sub_self]
      exact (Submodule.Quotient.mk_eq_zero (O V)).mp this
    have e := O_annihilates_Omega (adjointWeakModule V) m (vacuum_bottom V)
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,vacuum_action,
      oLevW_homogeneous _ _ hx,add_zero,
      show mode ((adjointWeakModule V).YM x) (k-1) V.vacuum = 0 from
        (V.creation x).2 _ (by omega),sub_zero] at e
    have z := (smul_eq_zero.mp e).resolve_right nz
    simpa [z,q] using hc.symm
  · intro h y
    obtain ⟨x,rfl⟩ := (O V).mkQ_surjective y
    refine Parity.by_grade V (fun u => ∃ c : ℂ, c • q V.vacuum = q u) ?_
      ⟨0,by simp⟩ ?_ x
    · intro k u hu
      rcases lt_trichotomy k 0 with neg|rfl|pos
      · rw [V.positivity _ neg,Submodule.mem_bot] at hu
        exact ⟨0,by simp [hu]⟩
      · rw [V.vacuum_grade,Submodule.mem_span_singleton] at hu
        obtain ⟨c,rfl⟩ := hu
        exact ⟨c,(map_smul q _ _).symm⟩
      · exact ⟨0,by rw [zero_smul]; exact ((Submodule.Quotient.mk_eq_zero (O V)).mpr (h k pos hu)).symm⟩
    · rintro a b ⟨c,hc⟩ ⟨d,hd⟩
      exact ⟨c+d,by rw [add_smul,hc,hd,map_add]⟩

#print axioms dimension_iff
end MonsterRoute.Canonical.ZhuTest
