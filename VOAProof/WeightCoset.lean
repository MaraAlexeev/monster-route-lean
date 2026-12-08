import VOA.Huang.FusionTop

/-! On lowest-weight modules the outer index support of every
ordinary product is automatic, including fractional shifts. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.Huang.FusionTop
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B P : LWModule W} {Y : IntertwiningModes A.carrier B.carrier P.carrier}

theorem weight_shift (M : LWModule W) {u : M.carrier} {α : ℂ}
    (h : u ∈ M.isMod.weight α) (n : u ≠ 0) : ∃ k : ℕ, α = M.h + k :=
  M.isLow _ (fun e => n (by rwa [e,Submodule.mem_bot] at h))

theorem weight_coset (i : IsIntertwiningOperator A.isMod B.isMod P.isMod Y)
    (a : ℂ) (n : a ∉ Set.range (fun k : ℤ => A.h+B.h-P.h-k-1))
    (u : A.carrier) (v : B.carrier) : Y a u v = 0 := by
  induction u using induction_weight (A₁:=A.isMod) with
  | h0 => rw [map_zero,LinearMap.zero_apply]
  | hadd _ _ h g => rw [map_add,LinearMap.add_apply,h,g,add_zero]
  | hhom α u hu =>
    induction v using induction_weight (A₁:=B.isMod) with
    | h0 => rw [map_zero]
    | hadd _ _ h g => rw [map_add,h,g,add_zero]
    | hhom β v hv =>
      by_contra ne
      obtain ⟨l,rfl⟩ := weight_shift A hu (fun e => ne (by rw [e,map_zero,LinearMap.zero_apply]))
      obtain ⟨m,rfl⟩ := weight_shift B hv (fun e => ne (by rw [e,map_zero]))
      obtain ⟨k,t⟩ := weight_shift P (mem_weight i hu hv a) ne
      exact n ⟨(k:ℤ)-l-m,by push_cast;linear_combination t⟩

theorem common_coset (i : IsIntertwiningOperator A.isMod B.isMod P.isMod Y)
    {p : ℂ} (h : ∀ a, a ∉ Set.range (fun k : ℤ => p-k-1) → ∀ u v, Y a u v = 0)
    (ne : Y ≠ 0) : ∃ k : ℤ, P.h = A.h+B.h-p+k := by
  by_contra no
  apply ne
  funext a
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  change Y a u v = 0
  by_cases b : a ∈ Set.range (fun k : ℤ => p-k-1)
  · apply weight_coset i a
    obtain ⟨n,rfl⟩ := b
    rintro ⟨m,e⟩
    exact no ⟨n-m,by push_cast;linear_combination -e⟩
  · exact h a b u v

#print axioms weight_coset
#print axioms common_coset
end MonsterRoute.Channels
