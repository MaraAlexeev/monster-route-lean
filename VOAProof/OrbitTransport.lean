import VOA.Modularity.Twisted

/-! Carry the constructed action to a specified column space. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA Module
set_option maxHeartbeats 1400000
variable {A M P : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ}
    (T : TwistedModule g N M) (e : M ≃ₗ[ℂ] P)

def carry : A →ₗ[ℂ] ℤ → End ℂ P where
  toFun u k := e.toLinearMap.comp ((T.YM u k).comp e.symm.toLinearMap)
  map_add' := by
    intro u v
    funext k
    apply LinearMap.ext
    intro x
    simp
  map_smul' := by
    intro c u
    funext k
    apply LinearMap.ext
    intro x
    simp

theorem carry_apply (u : A) (k : ℤ) (x : M) :
    carry T e u k (e x) = e (T.YM u k x) := by simp [carry]

private theorem carried_weight {a : ℂ} {x : P} (h : x ∈ (T.weight a).map e.toLinearMap) :
    carry T e V.conformalVector N x = a • x := by
  obtain ⟨y,t,rfl⟩ := h
  exact (carry_apply T e _ _ _).trans (by rw [T.L0_weight _ _ t,map_smul];rfl)

def transport : TwistedModule g N P where
  YM := carry T e
  vacuum_YM := by
    intro k
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [carry_apply,T.vacuum_YM]
    split <;> simp
  truncation := by
    intro u y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨k,h⟩ := T.truncation u x
    exact ⟨k,fun n l => by rw [carry_apply,h n l,map_zero]⟩
  support := by
    intro j u h k n
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [carry_apply,T.support j u h k n,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  jacobi := by
    intro j u h v y l k m hk
    obtain ⟨x,rfl⟩ := e.surjective y
    have a := congrArg e (T.jacobi j u h v x l k m hk)
    have eq {I : Type} (f : I → M) : e (∑ᶠ i, f i) = ∑ᶠ i, e (f i) := e.toAddEquiv.map_finsum f
    rw [eq,eq] at a
    simpa only [carry_apply,map_smul,map_sub] using a
  weight := fun a => (T.weight a).map e.toLinearMap
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact (carry T e V.conformalVector N).eigenspaces_iSupIndep.mono
        (fun a _ h => End.mem_eigenspace_iff.mpr (carried_weight T e h))
    · rw [← Submodule.map_iSup,T.isInternal.submodule_iSup_eq_top,Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective]
  L0_weight := fun _ _ => carried_weight T e
  finrank := by
    intro a
    let := T.finrank a
    infer_instance
  boundedBelow := by
    obtain ⟨b,h⟩ := T.boundedBelow
    exact ⟨b,fun a n => h a (fun z => n (by rw [z,Submodule.map_bot]))⟩

#print axioms transport
end MonsterRoute.Channels
