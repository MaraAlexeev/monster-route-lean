import DualShift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A separating family of graded functionals stable under the
transpose of the energy operator is the entire restricted dual. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

theorem finite_weights (f : RestrictedDual R) :
    ∃ s : Finset ℂ, ∀ z, z ∉ s → ∀ x ∈ R.weight z, pair R f x = 0 := by
  classical
  induction f using DirectSum.induction_on with
  | zero => exact ⟨∅,by simp⟩
  | of w a => exact ⟨{w},fun z out _ hx => off R a hx (fun e => out (by simp [e]))⟩
  | add f h a b =>
    obtain ⟨s,hs⟩ := a
    obtain ⟨t,ht⟩ := b
    exact ⟨s ∪ t,fun z out x hx => by
      rw [map_add,LinearMap.add_apply,hs z (fun m => out (mem_union_left _ m)) x hx,
        ht z (fun m => out (mem_union_right _ m)) x hx,add_zero]⟩

def cutTo (w : ℂ) (f : RestrictedDual R) := (pair R f).comp (R.weight w).subtype

theorem isolate (S : Submodule ℂ (RestrictedDual R))
    (L : End ℂ (RestrictedDual R)) (stable : ∀ f ∈ S, L f ∈ S)
    (act : ∀ f z x, x ∈ R.weight z → pair R (L f) x = z * pair R f x)
    (w : ℂ) (f) (hf : f ∈ S) : injAt R w (cutTo R w f) ∈ S := by
  classical
  obtain ⟨s,hs⟩ := finite_weights R f
  suffices h : ∀ t : Finset ℂ, ∀ g ∈ S,
      (∀ z, z ≠ w → z ∉ t → ∀ x ∈ R.weight z, pair R g x = 0) →
      injAt R w (cutTo R w g) ∈ S from h s f hf (fun z _ => hs z)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro g hg zero
    have eq : injAt R w (cutTo R w g) = g := by
      apply restrictedDual_ext_of_pairing
      intro z x hx
      by_cases e : z = w
      · subst z
        exact dualPairing_lof_self R hx (cutTo R w g)
      exact (off R _ hx (Ne.symm e)).trans (zero _ e (by simp) _ hx).symm
    rwa [eq]
  | @insert z t _ ih =>
    intro g hg zero
    by_cases e : z = w
    · exact ih g hg (fun b ne out => zero b ne (by simp [e,ne,out]))
    let h := (w-z)⁻¹ • (L g-z • g)
    have m : h ∈ S := S.smul_mem _ (S.sub_mem (stable g hg) (S.smul_mem _ hg))
    have val (b x) (hx : x ∈ R.weight b) :
        pair R h x = (w-z)⁻¹ * ((b-z)*pair R g x) := by
      simp only [h,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,act g b x hx]
      ring
    have eq : cutTo R w g = cutTo R w h := by
      apply LinearMap.ext
      intro x
      change pair R g x = pair R h x
      rw [val w _ x.property,inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm e))]
    rw [eq]
    refine ih h m fun b ne out x hx => ?_
    rw [val b x hx]
    by_cases bz : b = z
    · simp [bz]
    rw [zero b ne (by simp [bz,out]) x hx,mul_zero,mul_zero]

theorem whole (S : Submodule ℂ (RestrictedDual R))
    (L : End ℂ (RestrictedDual R)) (stable : ∀ f ∈ S, L f ∈ S)
    (act : ∀ f z x, x ∈ R.weight z → pair R (L f) x = z * pair R f x)
    (sep : ∀ x, (∀ f ∈ S, pair R f x = 0) → x = 0) : S = ⊤ := by
  have all (w : ℂ) (a : Dual ℂ (R.weight w)) : injAt R w a ∈ S := by
    let F : S →ₗ[ℂ] Dual ℂ (R.weight w) :=
      { toFun := fun f => cutTo R w f.val
        map_add' := by intro f h;ext x;simp [cutTo]
        map_smul' := by intro c f;ext x;simp [cutTo] }
    have := R.finrank w
    have z : F.range.dualCoannihilator = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact Subtype.ext (sep x (fun f hf =>
        (Submodule.mem_dualCoannihilator x).mp hx _ ⟨⟨f,hf⟩,rfl⟩))
    have top : F.range = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := F.range),z]
      simp
    obtain ⟨f,ef⟩ := LinearMap.range_eq_top.mp top a
    rw [← ef]
    exact isolate R S L stable act w f f.property
  apply top_unique
  rw [← (contragredientModule R).isInternal.submodule_iSup_eq_top]
  refine iSup_le fun w f hf => ?_
  obtain ⟨a,rfl⟩ := hf
  exact all w a

#print axioms whole
end MonsterRoute.Opposite
end
