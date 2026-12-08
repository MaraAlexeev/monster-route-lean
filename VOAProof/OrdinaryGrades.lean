import OrdinarySum
import OldEmbedding

/-! Integral ordinary rows with strictly positive nonidentity lowest
weights give the conformal grading required by seed reconstruction. -/
noncomputable section
namespace MonsterRoute.RowSum
open VOA VOA.VertexOperatorAlgebra Module Seeds
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {N : ℕ} [NeZero N] (M : ZMod N → LWModule W)

structure Ground where
  base : D ≃ₗ[ℂ] (M 0).carrier
  act : ∀ u k v, base (W.smul u k v) = (M 0).isMod.act u k (base v)
  live : W.vacuum ≠ 0
  integral : ∀ i, ∃ d : ℤ, (M i).h = d
  positive : ∀ i, i ≠ 0 → 0 < (M i).h.re

def fields := Set.range (weak M).YM
def translation := mode ((weak M).YM W.conformalVector) 0
def grade (k : ℤ) := weight M k

namespace Ground
variable {M} (P : Ground M)

def vac := put M 0 (P.base W.vacuum)

omit [NeZero N] in
theorem neutral (d : ℤ) (x : D) :
    P.base x ∈ (M 0).isMod.weight d ↔ x ∈ W.grading d := by
  rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff]
  have e : P.base (W.L 0 x) = (M 0).isMod.act W.conformalVector 1 (P.base x) :=
    P.act W.conformalVector 1 x
  refine ⟨fun h => P.base.injective ?_,fun h => eigenvector_mem_weight _ ?_⟩
  · rw [e,map_smul]
    exact (M 0).isMod.L0_weight _ _ h
  · rw [h,map_smul] at e
    exact e.symm

include P in
theorem internal : DirectSum.IsInternal (grade M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp (RowSum.internal M)).1.comp (Int.cast_injective (α:=ℂ))),top_unique ?_⟩
  rw [← (RowSum.internal M).submodule_iSup_eq_top]
  apply iSup_le
  intro w
  by_cases h : weight M w = ⊥
  · rw [h];exact bot_le
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,q⟩ : ∃ i, x i ≠ 0 := Classical.byContradiction fun t =>
    n (funext fun i => Classical.byContradiction fun v => t ⟨i,v⟩)
  obtain ⟨d,rfl⟩ := (M i).isLow w (fun z => q (z.le (m i)))
  obtain ⟨k,e⟩ := P.integral i
  rw [e,← Int.cast_natCast,← Int.cast_add]
  exact le_iSup (grade M) _

include P in
omit [NeZero N] in
theorem low {d : ℤ} (le : d ≤ 0) {x} (m : x ∈ grade M d) :
    ∃ u ∈ W.grading d, x = put M 0 (P.base u) := by
  obtain ⟨u,h⟩ := P.base.surjective (x 0)
  refine ⟨u,(P.neutral d u).mp (h.symm ▸ m 0),funext fun i => ?_⟩
  by_cases e : i=0
  · subst i
    rw [same,h]
  rw [off M e]
  by_contra nz
  obtain ⟨k,t⟩ := (M i).isLow _ (fun z => nz (z.le (m i)))
  have q := congrArg Complex.re t
  simp only [Complex.intCast_re,Complex.add_re,Complex.natCast_re] at q
  linarith [P.positive i e,Nat.cast_nonneg (α:=ℝ) k,show (d:ℝ) ≤ 0 by exact_mod_cast le]

theorem create (u : D) (k : ℤ) :
    (weak M).YM u k P.vac = put M 0 (P.base (W.smul u (-k-1) W.vacuum)) := by
  rw [P.act,← act_put,WeakModule.act_def,mode_apply,show -(-k-1)-1=k by omega]
  rfl

def stress : Stress (fields M) P.vac (translation M) where
  unit := ⟨_,⟨W.vacuum,rfl⟩,by rw [(weak M).vacuum_YM];simp,(weak M).vacuum_YM⟩
  w := (weak M).YM W.conformalVector
  supplied := ⟨_,rfl⟩
  translation := rfl
  c := W.centralCharge
  vir := Moonshine.VnatAxioms.module_virasoro (weak M)
  grade := grade M
  internal := P.internal
  finite d := finite M _
  lowest := by
    apply le_antisymm
    · intro x h
      obtain ⟨u,m,rfl⟩ := P.low le_rfl h
      rw [W.vacuum_grade] at m
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp m
      exact Submodule.mem_span_singleton.mpr ⟨a,by rw [map_smul,map_smul];rfl⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (put_weight M 0 ((P.neutral 0 _).mpr W.vacuum_mem))
  positive := by
    intro d neg
    apply bot_unique
    intro x h
    obtain ⟨u,m,rfl⟩ := P.low neg.le h
    rw [W.positivity d neg,Submodule.mem_bot] at m
    rw [m,map_zero,map_zero]
    exact zero_mem _
  weight d x := eigen M d x
  two := by
    rw [P.create,neg_zero,zero_sub,W.smul_vacuum_neg_one]
    exact put_weight M 0 ((P.neutral 2 _).mpr W.conformal_mem)

#print axioms stress
end Ground
end MonsterRoute.RowSum
