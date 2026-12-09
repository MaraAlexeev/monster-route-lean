import VOA.Huang.FusionUnit
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Tensor irreducibility by Jacobson density on one factor.
The mode algebra and density argument adapt Fedor K. Popov's
SchurWeylDLMProofDensity (LeanVOA, 2026, Apache 2.0) to a
lowest-weight module using the module Schur lemma in FusionUnit. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Density
open VOA VOA.Huang.FusionUnit Module TensorProduct
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B Y : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup Y] [Module ℂ Y] {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    (X : LWModule U)

def alg : Subalgebra ℂ (End ℂ X.carrier) :=
  Algebra.adjoin ℂ {f | ∃ u k, f = mode (X.isMod.YM u) k}

def gen (u : A) (k : ℤ) : alg X := ⟨mode (X.isMod.YM u) k,Algebra.subset_adjoin ⟨u,k,rfl⟩⟩

theorem simple (h : X.isMod.IsIrreducible) : IsSimpleModule (alg X) X.carrier := by
  let := h.1
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top := fun N => ?_ }
  let P : WeakModule.Submodule' X.isMod.toWeakModule :=
    ⟨N.restrictScalars ℂ,fun u k _ hx => N.smul_mem (gen X u k) hx⟩
  rcases h.2 P with e|e
  · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ℂ (alg X) X.carrier).mp e)
  exact Or.inr ((Submodule.restrictScalars_eq_top_iff ℂ (alg X) X.carrier).mp e)

theorem scalar (h : X.isMod.IsIrreducible) (f : End (alg X) X.carrier) :
    ∃ c : ℂ, ∀ x, f x = c • x := by
  let g := f.restrictScalars ℂ
  have acts : g ∈ homSpace X.isMod X.isMod := fun u k x => f.map_smul (gen X u k) x
  have unit : (LinearMap.id : End ℂ X.carrier) ∈ homSpace X.isMod X.isMod := fun _ _ _ => rfl
  let := h.1
  have nz : (LinearMap.id : End ℂ X.carrier) ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0:X.carrier)
    exact fun e => hx (LinearMap.congr_fun e x)
  obtain ⟨c,e⟩ := exists_smul_eq_of_hom (P₂ := X) (P₃ := X) h h acts unit nz
  exact ⟨c,fun x => (LinearMap.congr_fun e x).symm⟩

theorem dense (h : X.isMod.IsIrreducible) (f : End ℂ X.carrier) (s : Finset X.carrier) :
    ∃ a ∈ alg X, ∀ x ∈ s, a x = f x := by
  let := simple X h
  let F : End (End (alg X) X.carrier) X.carrier :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g x => by
        obtain ⟨c,e⟩ := scalar X h g
        simp only [RingHom.id_apply,End.smul_def]
        rw [e x,e (f x),map_smul] }
  obtain ⟨r,hr⟩ := jacobson_density F s
  exact ⟨r.val,r.property,fun x hx => (hr x hx).symm⟩

theorem invariant (S : Submodule ℂ (X.carrier ⊗[ℂ] Y))
    (left : ∀ u k z, z ∈ S → (mode (X.isMod.YM u) k).rTensor Y z ∈ S)
    {a} (ha : a ∈ alg X) : ∀ z ∈ S, a.rTensor Y z ∈ S := by
  unfold alg at ha
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨u,k,rfl⟩ := h
    exact left u k
  | algebraMap c =>
    intro z hz
    rw [show algebraMap ℂ (End ℂ X.carrier) c = c • LinearMap.id from
      LinearMap.ext (fun x => Module.algebraMap_end_apply ℂ ℂ X.carrier c x),
      LinearMap.rTensor_smul,LinearMap.rTensor_id,LinearMap.smul_apply,LinearMap.id_apply]
    exact S.smul_mem _ hz
  | add a b _ _ p q =>
    intro z hz
    rw [LinearMap.rTensor_add,LinearMap.add_apply]
    exact S.add_mem (p z hz) (q z hz)
  | mul a b _ _ p q =>
    intro z hz
    change (a.comp b).rTensor Y z ∈ S
    rw [LinearMap.rTensor_comp,LinearMap.comp_apply]
    exact p _ (q z hz)

theorem extract (h : X.isMod.IsIrreducible) (S : Submodule ℂ (X.carrier ⊗[ℂ] Y))
    (left : ∀ u k z, z ∈ S → (mode (X.isMod.YM u) k).rTensor Y z ∈ S)
    (nz : S ≠ ⊥) : ∃ y : Y, y ≠ 0 ∧ ∀ x : X.carrier, x ⊗ₜ[ℂ] y ∈ S := by
  classical
  obtain ⟨z,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  let b := Module.Free.chooseBasis ℂ X.carrier
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := Y) b
  let v := e z
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! t
    exact n (e.injective ((Finsupp.ext t).trans (map_zero e).symm))
  have expand : (∑ j ∈ v.support, b j ⊗ₜ[ℂ] v j) = z :=
    (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b v).symm.trans (e.symm_apply_apply z)
  refine ⟨v i,hi,fun x => ?_⟩
  let f := (b.coord i).smulRight x
  obtain ⟨a,ma,t⟩ := dense X h f (v.support.image b)
  have d := invariant X S left ma _ m
  rw [← expand,map_sum,Finset.sum_eq_single i] at d
  · rw [LinearMap.rTensor_tmul,t _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hi))] at d
    simpa [f] using d
  · intro j hj ne
    rw [LinearMap.rTensor_tmul,t _ (Finset.mem_image_of_mem _ hj)]
    simp [f,Ne.symm ne]
  · exact fun a => (a (Finsupp.mem_support_iff.mpr hi)).elim

theorem full (h : X.isMod.IsIrreducible) (T : OrdVModule V Y) (t : T.IsIrreducible)
    (S : Submodule ℂ (X.carrier ⊗[ℂ] Y))
    (left : ∀ u k z, z ∈ S → (mode (X.isMod.YM u) k).rTensor Y z ∈ S)
    (right : ∀ b k z, z ∈ S → (mode (T.YM b) k).lTensor X.carrier z ∈ S)
    (nz : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨y,ny,a⟩ := extract X h S left nz
  apply top_unique
  rw [← TensorProduct.span_tmul_eq_top ℂ X.carrier Y,Submodule.span_le]
  rintro _ ⟨x,f,rfl⟩
  let P : WeakModule.Submodule' T.toWeakModule :=
    ⟨S.comap (TensorProduct.mk ℂ _ _ x),fun b k z m => by
      change x ⊗ₜ[ℂ] mode (T.YM b) k z ∈ S
      rw [← LinearMap.lTensor_tmul]
      exact right b k _ m⟩
  have m : y ∈ P.carrier := a x
  rcases t.2 P with e|e
  · exact (ny ((Submodule.mem_bot ℂ).mp (e ▸ m))).elim
  exact e.ge (show f ∈ (⊤ : Submodule ℂ Y) from trivial)

#print axioms full
end MonsterRoute.Reflection.Single.Density
end
