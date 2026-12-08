import OldReturns

/-! Separation across rows and weights. For any nonzero homogeneous
input, choose a surviving coefficient. Other rows give zero for its
acting charge. Other weights land in different output grades. Thus
the same marks separate arbitrary finite sums. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA Module
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
variable {A M B I J : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra A} {g : Aut V}

namespace OldReturns
variable [DecidableEq I] [DecidableEq J] (S : I → Submodule ℂ M) (W : J → Submodule ℂ B)
    (s : DirectSum.IsInternal S) (w : DirectSum.IsInternal W)
    (read : A → ℤ → M →ₗ[ℂ] B)

def SeparatedOnGrades (g : Aut V) : Prop :=
  ∀ i x, x ∈ S i → x ≠ 0 →
    ∃ j u, u ∈ g.twistedEigenspace 2 j ∧ ∃ k : ℤ, (k+j)%2 = 0 ∧ read u k x ≠ 0 ∧
      ∃ b, read u k x ∈ W b ∧ ∀ a, a ≠ i → ∀ y ∈ S a,
        read u k y = 0 ∨ ∃ c, c ≠ b ∧ read u k y ∈ W c

include s w in
theorem detect_grades (sep : SeparatedOnGrades S W read g) (x : M) (nx : x ≠ 0) :
    ∃ j u, u ∈ g.twistedEigenspace 2 j ∧ ∃ k : ℤ, (k+j)%2 = 0 ∧ read u k x ≠ 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition S s
  let := DirectSum.IsInternal.chooseDecomposition W w
  obtain ⟨i,hi⟩ : ∃ i, (DirectSum.decompose S x i).val ≠ 0 := by
    by_contra! no
    apply nx
    apply (DirectSum.decomposeLinearEquiv S).injective
    rw [map_zero]
    exact DFinsupp.ext (fun i => Subtype.ext (no i))
  let y := DirectSum.decompose S x i
  obtain ⟨j,u,p,k,q,n,b,m,off⟩ := sep i y.val y.property hi
  refine ⟨j,u,p,k,q,fun z => n ?_⟩
  let left := ((W b).subtype.comp (DirectSum.component ℂ J (fun a => W a) b)).comp
    ((DirectSum.decomposeLinearEquiv W).toLinearMap.comp (read u k))
  let right := (read u k).comp (((S i).subtype.comp (DirectSum.component ℂ I (fun a => S a) i)).comp
    (DirectSum.decomposeLinearEquiv S).toLinearMap)
  let qout := ((W b).subtype.comp (DirectSum.component ℂ J (fun a => W a) b)).comp
    (DirectSum.decomposeLinearEquiv W).toLinearMap
  have e : left = qout.comp right := by
    rw [← sub_eq_zero,← LinearMap.ker_eq_top]
    apply top_unique
    rw [← s.submodule_iSup_eq_top]
    refine iSup_le fun a t ht => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change (DirectSum.decompose W (read u k t) b).val =
      (DirectSum.decompose W (read u k (DirectSum.decompose S t i).val) b).val
    by_cases eq : a = i
    · subst a
      rw [DirectSum.decompose_of_mem_same S ht]
    rw [DirectSum.decompose_of_mem_ne S ht eq,map_zero]
    rcases off a eq t ht with z|⟨c,nc,mc⟩
    · rw [z]
    rw [DirectSum.decompose_of_mem_ne W mc nc]
    simp
  have t := LinearMap.congr_fun e x
  change (DirectSum.decompose W (read u k x) b).val =
    (DirectSum.decompose W (read u k y.val) b).val at t
  rw [z,DirectSum.decompose_of_mem_same W m] at t
  simpa using t.symm

def of_grades (s : DirectSum.IsInternal S) (w : DirectSum.IsInternal W) (sep : SeparatedOnGrades S W read g) : OldReturns g M B :=
  ⟨read,detect_grades S W s w read sep⟩

#print axioms detect_grades
end OldReturns
end MonsterRoute.Fractional.Column
