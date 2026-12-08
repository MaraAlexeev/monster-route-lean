import HalfJacobi

/-! Recover a vector in a prescribed finite-dimensional grade from all
its scalar returns. Only finite linear dependencies between the probes
need checking, even if the family of probes is infinite. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open Module
set_option maxHeartbeats 1200000
variable {I M : Type} [AddCommGroup M] [Module ℂ M]

def Fits (P : I → Dual ℂ M) (y : I → ℂ) : Prop :=
  LinearMap.ker (Finsupp.linearCombination ℂ P) ≤
    LinearMap.ker (Finsupp.linearCombination ℂ y)

theorem fits_of_vector (P : I → Dual ℂ M) (x : M) : Fits P (fun i => P i x) := by
  intro f h
  have eq : Finsupp.linearCombination ℂ (fun i => P i x) =
      (Dual.eval ℂ M x).comp (Finsupp.linearCombination ℂ P) := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext
    intro c
    simp
  rw [LinearMap.mem_ker,eq,LinearMap.comp_apply,LinearMap.mem_ker.mp h,map_zero]

theorem interpolate [FiniteDimensional ℂ M] (P : I → Dual ℂ M) (y : I → ℂ)
    (fit : Fits P y) : ∃ x, ∀ i, P i x = y i := by
  let p := Finsupp.linearCombination ℂ P
  let q := Finsupp.linearCombination ℂ y
  have h : q ∈ LinearMap.range p.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    exact fun _ m => LinearMap.mem_ker.mp (fit m)
  obtain ⟨f,e⟩ := h
  refine ⟨(Module.evalEquiv ℂ M).symm f,fun i => ?_⟩
  have t : f (p (Finsupp.single i 1)) = q (Finsupp.single i 1) :=
    LinearMap.congr_fun e (Finsupp.single i 1)
  simpa [p,q] using t

/-- Work on a chosen grade of a possibly infinite-dimensional column. -/
theorem on_grade (P : I → Dual ℂ M) (sep : ∀ x, (∀ i, P i x = 0) → x = 0)
    (S : Submodule ℂ M) [FiniteDimensional ℂ S] (y : I → ℂ)
    (fit : Fits (fun i => (P i).comp S.subtype) y) :
    ∃! x, x ∈ S ∧ ∀ i, P i x = y i := by
  obtain ⟨x,h⟩ := interpolate _ y fit
  refine ⟨x.val,⟨x.property,h⟩,fun z hz => sub_eq_zero.mp (sep _ (fun i => ?_))⟩
  rw [map_sub,hz.2,show P i x.val = _ from h i,sub_self]

#print axioms on_grade
end MonsterRoute.Fractional.Column
