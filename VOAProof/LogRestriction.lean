import VOA.Modules.LogVModule
import VOA.Modules.OrdSubmodule
import VOA.Classification.COne.PlusSplittingSpectrum

/-! Restrict an actual logarithmic module to a mode-stable subspace.
No cofiniteness or semisimplicity is used. This gives concrete images
for grade projections and tests monicity on cyclic submodules. -/
noncomputable section
namespace MonsterRoute.LogRestriction
open VOA VOA.Classification.COne.PlusSplitting
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (N : LogVModule V M)
    (P : WeakModule.Submodule' N.toWeakModule)

private theorem finite_orbit (x : M) : ∃ S : Submodule ℂ M,
    FiniteDimensional ℂ S ∧ x ∈ S ∧ ∀ y ∈ S, N.L0op y ∈ S := by
  classical
  let _ : DirectSum.Decomposition N.weight := N.isInternal.chooseDecomposition
  obtain ⟨s,eq,_⟩ := exists_sum_homogProj N.weight x
  have fd : ∀ a, FiniteDimensional ℂ (N.weight a) := N.finrank
  refine ⟨s.sup N.weight, inferInstance, ?_, ?_⟩
  · rw [← eq]
    exact Submodule.sum_mem _ (fun a ha => Finset.le_sup (f := N.weight) ha
      (homogProj_mem N.weight a x))
  · have le : s.sup N.weight ≤ (s.sup N.weight).comap N.L0op :=
      Finset.sup_le (fun a ha _ hy => Finset.le_sup (f := N.weight) ha (N.L0op_mem_weight hy))
    exact fun _ hy => le hy

private theorem internal : DirectSum.IsInternal (fun a => (N.weight a).comap P.carrier.subtype) := by
  classical
  let _ : DirectSum.Decomposition N.weight := N.isInternal.chooseDecomposition
  apply isInternal_comap N.weight
  intro a x hx
  have eq := eq_iSup_inf_maxGenEigenspace_of_locally_finite N.L0op (finite_orbit N)
    P.carrier (fun y hy => P.act_mem V.conformalVector 1 hy)
  rw [eq] at hx
  refine Submodule.iSup_induction _ (motive := fun y => homogProj N.weight a y ∈ P.carrier)
    hx ?_ (by simp) (fun _ _ u v => by rw [map_add]; exact P.carrier.add_mem u v)
  intro b y hy
  have m : y ∈ N.weight b := by rw [N.weight_eq_maxGenEigenspace]; exact hy.2
  by_cases h : b = a
  · subst b
    rw [homogProj_of_mem _ m]
    exact hy.1
  · rw [homogProj_of_mem_ne _ h m]
    exact P.carrier.zero_mem

def sub : LogVModule V P.carrier where
  toWeakModule := N.toWeakModule.submodule P
  weight a := (N.weight a).comap P.carrier.subtype
  isInternal := internal N P
  weight_le_maxGenEigenspace a := by
    let h : ∀ x ∈ P.carrier, N.L0op x ∈ P.carrier :=
      fun _ hx => P.act_mem V.conformalVector 1 hx
    change (N.weight a).comap P.carrier.subtype ≤
      Module.End.genEigenspace (LinearMap.restrict N.L0op h) a ⊤
    rw [Module.End.genEigenspace_restrict,N.weight_eq_maxGenEigenspace]
  finrank a := by
    have fd := N.finrank a
    let S := (N.weight a).comap P.carrier.subtype
    let f : S →ₗ[ℂ] N.weight a :=
      (P.carrier.subtype.comp S.subtype).codRestrict _ (fun x => x.property)
    apply FiniteDimensional.of_injective f
    exact fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v : N.weight a => v.val) eq))
  boundedBelow := by
    obtain ⟨b,h⟩ := N.boundedBelow
    refine ⟨b,fun a ne => h a (fun z => ne ?_)⟩
    rw [z,Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr P.carrier.subtype_injective

#print axioms sub
end MonsterRoute.LogRestriction
