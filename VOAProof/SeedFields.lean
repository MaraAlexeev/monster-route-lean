import SeedClosure

/-! Reconstruction from a vacuum cyclic for the supplied fields.
Using the space of fields in SeedClosure, no independent state-field
map or Jacobi identity has to be supplied for descendants. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.Reconstruction Module
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {a b : FormalDist (End ℂ A)} {T : End ℂ A} {vac : A} {S : Set (FormalDist (End ℂ A))}

def fields (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) :
    Submodule ℂ (FormalDist (End ℂ A)) where
  carrier := {a | Family S vac T a}
  zero_mem' := ⟨Fld.isField_zero,fun _ _ => rfl,DCovariant.zero,
    fun _ _ => Local.zero_left _⟩
  add_mem' := by
    intro a b (x : Family S vac T a) (y : Family S vac T b)
    refine ⟨Fld.isField_add x.field y.field,?_,x.cov.add y.cov,
      fun _ h => Local.add_left (x.double _ h) (y.double _ h)⟩
    intro q h
    change a q vac + b q vac = 0
    rw [x.create q h,y.create q h,add_zero]
  smul_mem' := by
    intro c a (x : Family S vac T a)
    refine ⟨Fld.isField_smul c x.field,?_,DCovariant.smul c x.cov,
      fun _ h => VertexOperatorAlgebra.Local.smul' c (x.double _ h)⟩
    intro q h
    change c • a q vac = 0
    rw [x.create q h,smul_zero]

structure System (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) : Prop where
  pairs : ∀ a ∈ S, ∀ b ∈ S, Local a b
  seeds : ∀ a ∈ S, Family S vac T a
  tv : T vac = 0
  span : space S vac T = ⊤

namespace System
variable (H : System S vac T)
def atVac (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) :=
  (evalAt 0 vac).comp (fields S vac T).subtype

include H in
theorem bijective : Function.Bijective (atVac S vac T) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f e
    have x : Family S vac T f.val := f.property
    apply Subtype.ext
    exact field_eq_zero_of_vacuum vac f.val
      (fun b : {b // Family S vac T b} => b.val 0 vac) Subtype.val
      (fun b => Family.mutually H.pairs x b.property) (fun _ => rfl)
      (fun b => b.property.create)
      (tower_unique x.cov DCovariant.zero H.tv e x.create (fun _ _ => rfl)) H.span
  · rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← H.span]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,y⟩,rfl⟩
    exact ⟨⟨b,y⟩,rfl⟩

def equiv := LinearEquiv.ofBijective (atVac S vac T) H.bijective
def Y := (fields S vac T).subtype.comp H.equiv.symm.toLinearMap

theorem mem (u) : Family S vac T (H.Y u) := (H.equiv.symm u).property
theorem base (u) : H.Y u 0 vac = u := H.equiv.apply_symm_apply u
theorem given (x : Family S vac T a) : H.Y (a 0 vac) = a :=
  congrArg Subtype.val (H.equiv.symm_apply_apply (⟨a,x⟩ : fields S vac T))

theorem translate (u) : H.Y (T u) = deriv (H.Y u) := by
  have e := DFunLike.congr_fun ((H.mem u).cov 0) vac
  rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,H.base,H.tv,map_zero,sub_zero] at e
  have f : deriv (H.Y u) 0 vac = T u := by rw [deriv_apply];exact e.symm
  exact f ▸ H.given (H.mem u).diff

theorem singular (u v) (k : ℕ) :
    H.Y (mode (H.Y u) k v) = cCoeff k (bracketDist (H.Y u) (H.Y v)) := by
  have h := H.given (Family.singular H.pairs (H.mem u) (H.mem v) k)
  change H.Y (mulBySubPow k (bracketDist (H.Y u) (H.Y v)) (-1) 0 vac) = _ at h
  rw [← applyVec_apply,applyVec_mulBySubPow,
    mulBySubPow_diag_of_quadrant (Family.corner (H.mem u) (H.mem v)) k (-1) (by omega),
    applyVec_apply,bracketDist_apply,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    (H.mem u).create _ (by omega),map_zero,sub_zero,H.base,show -1-(k:ℤ) = -(k:ℤ)-1 by ring] at h
  exact h

#print axioms bijective
#print axioms singular
end System
end MonsterRoute.Seeds
