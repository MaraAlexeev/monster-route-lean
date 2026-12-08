import Classes

/-! Change the source coordinates of a twisted module while preserving
the actual fractional fields and weight spaces. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}

variable {M : Type} [AddCommGroup M] [Module ℂ M] {N : ℕ}
variable (j : Inclusion V W) (h : ∀ x, z (j.f x) = j.f (g x))

include h in
theorem eigen_map (i) {u} (hu : u ∈ g.twistedEigenspace N i) :
    j.f u ∈ z.twistedEigenspace N i := by
  rw [Aut.twistedEigenspace,End.mem_eigenspace_iff] at hu ⊢
  change g u = _ at hu
  change z (j.f u) = _
  rw [h,hu,map_smul]

def pull (T : TwistedModule z N M) : TwistedModule g N M where
  YM := T.YM.comp j.f
  vacuum_YM := fun k => by rw [LinearMap.comp_apply,j.hom.map_vacuum,T.vacuum_YM]
  truncation := fun u => T.truncation (j.f u)
  support := fun i _ hu => T.support i _ (eigen_map j h i hu)
  jacobi := by
    intro i u hu v x l k m e
    simp only [LinearMap.comp_apply,j.hom.map_smul]
    exact T.jacobi i _ (eigen_map j h i hu) _ x l k m e
  weight := T.weight
  isInternal := T.isInternal
  L0_weight := fun w x hx => by rw [LinearMap.comp_apply,j.conformal,T.L0_weight _ _ hx]
  finrank := T.finrank
  boundedBelow := T.boundedBelow

def restrict : ExtendsFixed g (orbifoldVOA (Subgroup.zpowers z)) :=
  (forgetFixed z).factor (j.comp (forgetFixed g)) (by
    intro x
    have a : g x.val = x.val := x.property _ (Subgroup.mem_zpowers _)
    exact ⟨⟨j.f x.val,fixed_mem z ((h x.val).trans (congrArg j.f a))⟩,rfl⟩)

theorem restrict_val (x) : ((restrict j h).f x).val = j.f x.val :=
  (forgetFixed z).factor_apply (j.comp (forgetFixed g)) _ x

theorem restrict_surj (bij : Function.Bijective j.f) :
    Function.Surjective (restrict j h).f := by
  intro y
  obtain ⟨x,e⟩ := bij.2 y.val
  have a : z y.val = y.val := y.property _ (Subgroup.mem_zpowers _)
  have b : g x = x := j.inj (by rw [← h,e,a])
  exact ⟨⟨x,fixed_mem g b⟩,Subtype.ext ((restrict_val j h _).trans e)⟩

#print axioms pull
#print axioms restrict_surj
end MonsterRoute.DoubleCover
