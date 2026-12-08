import ReturnWeights

/-! On one finite-dimensional output weight only finitely many
return indices are needed. Choose a finite set for which the
common kernel has least possible dimension. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open Module
variable {E A : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup A] [Module ℂ A]

structure Window (L : E →ₗ[ℂ] (ℤ → A)) where
  indices : Finset ℤ
  decode : (↥indices → A) →ₗ[ℂ] E
  left : ∀ x, decode (fun k => L x k.val) = x

theorem finite_window [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] (ℤ → A))
    (inj : Function.Injective L) : Nonempty (Window L) := by
  classical
  let K (s : Finset ℤ) : Submodule ℂ E :=
    ⨅ m ∈ s, ((LinearMap.proj m).comp L).ker
  have spec (s : Finset ℤ) (x : E) : x ∈ K s ↔ ∀ m ∈ s, L x m = 0 := by
    simp [K,Submodule.mem_iInf]
  have ex : ∃ d : ℕ, ∃ s, finrank ℂ (K s) = d := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec ex
  have same (m : ℤ) : K (insert m s) = K s := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      exact (spec _ _).mpr fun t ht => (spec _ _).mp hx t (Finset.mem_insert_of_mem ht)
    · rw [hs]
      exact Nat.find_min' ex ⟨insert m s,rfl⟩
  let f : E →ₗ[ℂ] (↥s → A) := LinearMap.pi fun m => (LinearMap.proj m.val).comp L
  have ker : f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have sx : x ∈ K s := (spec _ _).mpr fun m hm => congrFun (LinearMap.mem_ker.mp hx) ⟨m,hm⟩
    apply (Submodule.mem_bot ℂ).mpr
    apply inj
    rw [map_zero]
    funext m
    exact (spec _ _).mp (show x ∈ K (insert m s) by rwa [same]) m (Finset.mem_insert_self _ _)
  obtain ⟨D,hD⟩ := f.exists_leftInverse_of_injective ker
  exact ⟨⟨s,D,fun x => LinearMap.congr_fun hD x⟩⟩

#print axioms finite_window
end MonsterRoute.PowerSectors.Desc
end
