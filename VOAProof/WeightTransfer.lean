import VOA.Modules.AdmissibleSemisimpleDecomp
import VOA.Modules.OrdSubmodule
import VOA.Modules.RationalityLattice
import VOA.Core.SuperNearVOA

/-! A mode identity on one weight of each ordinary simple extends
to that weight on an arbitrary ordinary module. This works without
choosing an identification with an external direct sum. -/
noncomputable section
namespace MonsterRoute.WeightTransfer
open VOA
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (N : OrdVModule V M)

private theorem simple (P : WeakModule.Submodule' N.toWeakModule)
    (live : P.carrier ≠ ⊥)
    (minimal : ∀ Q : WeakModule.Submodule' N.toWeakModule,
      Q.carrier ≤ P.carrier → Q.carrier = ⊥ ∨ Q.carrier = P.carrier) :
    (N.submodule P).IsIrreducible := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  refine ⟨⟨⟨⟨x,hx⟩,0,fun eq => nx (congrArg Subtype.val eq)⟩⟩,fun Q => ?_⟩
  let R : WeakModule.Submodule' N.toWeakModule :=
    { carrier := Q.carrier.map P.carrier.subtype
      act_mem := by
        rintro u k _ ⟨v,hv,rfl⟩
        exact ⟨_,Q.act_mem u k hv,rfl⟩ }
  rcases minimal R (by rintro _ ⟨v,_,rfl⟩; exact v.property) with z | t
  · left
    apply eq_bot_iff.mpr
    intro v hv
    apply Subtype.ext
    exact z.le (show v.val ∈ R.carrier from ⟨v,hv,rfl⟩)
  · right
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨w,hw,e⟩ := t.ge v.property
    exact (show w = v from Subtype.ext e) ▸ hw

theorem mode_zero (rat : AdmissiblyRational V) (a : ℂ) (u : A) (k : ℤ)
    (van : ∀ {B : Type} [AddCommGroup B] [Module ℂ B] (T : OrdVModule V B),
      T.IsIrreducible → ∀ y ∈ T.weight a, T.toWeakModule.act u k y = 0)
    (x : M) (hx : x ∈ N.weight a) : N.toWeakModule.act u k x = 0 := by
  classical
  let _ : DirectSum.Decomposition N.weight := N.isInternal.chooseDecomposition
  obtain ⟨lev,neg,int,act⟩ := N.hasAdmissibleRefinement
  let L := AdmissibleModule.mk N.toWeakModule lev neg int act
  obtain ⟨J,P,_,top,atom⟩ := rat.exists_iSupIndep_irreducible L
  let d := (mode (N.YM u) k).comp (homogProj N.weight a)
  have all : (⨆ j, (P j).carrier) ≤ LinearMap.ker d := by
    refine iSup_le (fun j y hy => ?_)
    have mem : homogProj N.weight a y ∈ (P j).carrier := by
      rw [homogProj_apply]
      by_cases hz : DirectSum.decompose N.weight y a = 0
      · simp [hz]
      · apply N.component_mem_of_invariant (P j) hy
        simpa only [DFinsupp.mem_support_iff] using hz
    have eq := van (N.submodule (P j)) (simple N _ (atom j).1 (atom j).2)
      ⟨_,mem⟩ (homogProj_mem N.weight a y)
    exact congrArg Subtype.val eq
  have z : mode (N.YM u) k (homogProj N.weight a x) = 0 :=
    all (top.ge (show x ∈ (⊤ : Submodule ℂ M) from trivial))
  rw [homogProj_of_mem _ hx] at z
  exact z

#print axioms mode_zero
end MonsterRoute.WeightTransfer
