import Extension

noncomputable section
namespace MonsterRoute
open VOA
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B} {W : VertexOperatorAlgebra C}

def Inclusion.comp (j : Inclusion V W) (i : Inclusion U V) : Inclusion U W where
  f := j.f.comp i.f
  inj := j.inj.comp i.inj
  conformal := by rw [LinearMap.comp_apply,i.conformal,j.conformal]
  hom := ⟨by rw [LinearMap.comp_apply,i.hom.map_vacuum,j.hom.map_vacuum],
    fun x n y => by simp only [LinearMap.comp_apply,i.hom.map_smul,j.hom.map_smul]⟩

def forgetFixed (g : Aut V) : ExtendsFixed g V where
  f := (orbifold (Subgroup.zpowers g)).carrier.subtype
  inj := Subtype.val_injective
  conformal := rfl
  hom := ⟨rfl,fun _ _ _ => rfl⟩

def Inclusion.factor (j : Inclusion V W) (i : Inclusion U W)
    (h : ∀ a, i.f a ∈ LinearMap.range j.f) : Inclusion U V := by
  let e := LinearEquiv.ofInjective j.f j.inj
  let f := e.symm.toLinearMap.comp (i.f.codRestrict _ h)
  have eq (a : A) : j.f (f a) = i.f a := congrArg Subtype.val (e.apply_symm_apply ⟨i.f a,h a⟩)
  refine ⟨f,?_,⟨?_,?_⟩,?_⟩
  · intro x y hxy
    apply i.inj
    rw [← eq,← eq,hxy]
  · apply j.inj
    rw [eq,i.hom.map_vacuum,j.hom.map_vacuum]
  · intro x n y
    apply j.inj
    rw [eq,i.hom.map_smul,j.hom.map_smul,eq,eq]
  · apply j.inj
    rw [eq,i.conformal,j.conformal]

#print axioms Inclusion.factor
end MonsterRoute
