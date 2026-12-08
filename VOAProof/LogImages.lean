import VOA.Modules.LogTensorTargets
import VOA.Modules.ZhuVermaAnArchVModQuot

/-! Concrete image gradings. A surjective weak-module map out of a
logarithmic module transports its grading by taking images. Distinct
generalized eigenvalues give independence even for nonsemisimple L₀.
Finite generation is preserved by the same map. -/
noncomputable section
namespace MonsterRoute.LogRestriction
open VOA VOA.LogTensor
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {A M F : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup F] [Module ℂ F] {V : VertexOperatorAlgebra A}

theorem generators {S : WeakModule V M} {T : WeakModule V F}
    (f : M →ₗ[ℂ] F) (sur : Function.Surjective f)
    (act : ∀ u k x, f (mode (S.YM u) k x) = mode (T.YM u) k (f x))
    (fg : FinGen S) : FinGen T := by
  obtain ⟨s,fin,gen⟩ := fg
  refine ⟨f '' s,fin.image _,fun Q inc stable => ?_⟩
  have h : Q.comap f = ⊤ := by
    apply gen
    · exact fun x hx => inc ⟨x,hx,rfl⟩
    · intro u k x hx
      exact show f (mode (S.YM u) k x) ∈ Q by rw [act]; exact stable u k _ hx
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x,rfl⟩ := sur y
  exact h.ge (show x ∈ (⊤ : Submodule ℂ M) from trivial)

def image (N : LogVModule V M) (T : WeakModule V F) (f : M →ₗ[ℂ] F)
    (sur : Function.Surjective f)
    (act : ∀ u k x, f (mode (N.YM u) k x) = mode (T.YM u) k (f x)) :
    LogVModule V F := by
  let L := mode (T.YM V.conformalVector) 1
  have comm : L.comp f = f.comp N.L0op :=
    LinearMap.ext (fun x => (act V.conformalVector 1 x).symm)
  have le (a : ℂ) : (N.weight a).map f ≤ L.maxGenEigenspace a := by
    rw [N.weight_eq_maxGenEigenspace]
    exact Module.End.map_genEigenspace_le f comm a ⊤
  refine { toWeakModule := T
           weight := fun a => (N.weight a).map f
           isInternal := ?_
           weight_le_maxGenEigenspace := le
           finrank := ?_
           boundedBelow := ?_ }
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(L.independent_genEigenspace ⊤).mono le, ?_⟩
    rw [← Submodule.map_iSup,N.isInternal.submodule_iSup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr sur
  · intro a
    have fd := N.finrank a
    infer_instance
  · obtain ⟨b,h⟩ := N.boundedBelow
    exact ⟨b,fun a ne => h a (fun z => ne (by rw [z,Submodule.map_bot]))⟩

variable (N : LogVModule V M) (P : WeakModule.Submodule' N.toWeakModule)

def quotient : LogVModule V (M ⧸ P.carrier) :=
  image N (N.toWeakModule.quotient P) P.carrier.mkQ P.carrier.mkQ_surjective
    (fun u k x => (N.toWeakModule.quotient_act_mk P u k x).symm)

theorem quotient_generated (fg : FinGen N.toWeakModule) :
    FinGen (quotient N P).toWeakModule :=
  generators P.carrier.mkQ P.carrier.mkQ_surjective
    (fun u k x => (N.toWeakModule.quotient_act_mk P u k x).symm) fg

#print axioms image
#print axioms quotient_generated
end MonsterRoute.LogRestriction
