import LogRestriction
import VOA.Modules.LogTensorTargets

/-! Test injectivity by a cyclic logarithmic module. The cyclic object
is finitely generated even when the ambient module is not. -/
noncomputable section
namespace MonsterRoute.LogRestriction
open VOA VOA.LogTensor
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (N : LogVModule V M)

def point (x : M) : WeakModule.Submodule' N.toWeakModule where
  carrier :=
    { carrier := {y | ∀ P : WeakModule.Submodule' N.toWeakModule, x ∈ P.carrier → y ∈ P.carrier}
      zero_mem' := fun P _ => P.carrier.zero_mem
      add_mem' := fun ha hb P h => P.carrier.add_mem (ha P h) (hb P h)
      smul_mem' := fun c _ ha P h => P.carrier.smul_mem c (ha P h) }
  act_mem := fun u k _ hy P h => P.act_mem u k (hy P h)

def marked (x : M) : (point N x).carrier := ⟨x,fun _ h => h⟩

theorem point_generated (x : M) : FinGen (sub N (point N x)).toWeakModule := by
  refine ⟨{marked N x},Set.finite_singleton _,fun Q inc stable => ?_⟩
  let S : WeakModule.Submodule' N.toWeakModule :=
    { carrier := Q.map (point N x).carrier.subtype
      act_mem := by
        rintro u k _ ⟨y,hy,rfl⟩
        exact ⟨_,stable u k y hy,rfl⟩ }
  have hx : x ∈ S.carrier := ⟨marked N x,inc (Set.mem_singleton _),rfl⟩
  apply eq_top_iff.mpr
  intro y _
  have h : y.val ∈ S.carrier := y.property S hx
  obtain ⟨w,hw,e⟩ := h
  exact (show w = y from Subtype.ext e) ▸ hw

#print axioms point_generated
end MonsterRoute.LogRestriction
