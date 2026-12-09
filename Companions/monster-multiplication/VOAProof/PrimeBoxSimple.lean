import PrimeBoxIdeal

/-! Simplicity of the ordinary extension, using the unique weight-zero
line and the nonzero opposite arrows. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [AddCommGroup G] [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

namespace Normalized
variable (A : Normalized L) (s : Spectrum L) {P : Cocycle G Phase}
    (e : A.Exchange P) (c : P.Solution)

theorem simple (nv : V.vacuum ≠ 0) : (A.build s e c).IsSimple := by
  let W := A.build s e c
  have alive : W.vacuum ≠ 0 := fun z => nv (A.base_inj (z.trans (map_zero _).symm))
  refine ⟨fun z => alive (z.le (show W.vacuum ∈ (⊤ : Submodule ℂ (Space L)) from trivial)),fun I ideal => ?_⟩
  by_cases zero : I = ⊥
  · exact Or.inl zero
  right
  apply InvariantForm.ideal_eq_top_of_vacuum_mem ideal
  by_contra no
  obtain ⟨x,m,t⟩ := A.reaches s e c I ideal zero
  let := DirectSum.IsInternal.chooseDecomposition W.grading W.isInternal
  let Q := ((W.grading 0).subtype.comp (DirectSum.component ℂ ℤ (fun i => W.grading i) 0)).comp
    (DirectSum.decomposeLinearEquiv W.grading).toLinearMap
  have sub : I ≤ LinearMap.ker (Q.comp (proj L 0)) := by
    rw [show I = ⨆ d : ℤ, I ⊓ W.grading d from QuotVOA.isGradedIdeal_of_isIdeal ideal]
    refine iSup_le fun d y hy => ?_
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    by_cases z : d = 0
    · subst d
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (W.vacuum_grade.le hy.2)
      by_cases az : a = 0
      · rw [← eq,az,zero_smul,map_zero,map_zero]
      exact (no ((I.smul_mem_iff az).mp (eq.symm ▸ hy.1))).elim
    have g : proj L 0 y ∈ W.grading d := (A.conformal s e).project 0 d y hy.2
    exact DirectSum.decompose_of_mem_ne W.grading g z
  have f := sub m
  rw [LinearMap.mem_ker,LinearMap.comp_apply,t] at f
  exact alive ((DirectSum.decompose_of_mem_same W.grading W.vacuum_mem).symm.trans f)

#print axioms simple
end Normalized
end MonsterRoute.Canonical.Subdivision.Boxes
