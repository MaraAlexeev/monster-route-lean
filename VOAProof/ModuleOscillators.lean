import JointSpectrum

/-! A vector can excite only finitely many oscillator directions.
Remove one exceptional direction at a time, using its dual creation operator. -/
noncomputable section
namespace MonsterRoute.Canonical
open Module VOA.Classification.COne
variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem oscillator_span {ι : Type} (B A : ι → End ℂ M) (c : ι → ℂ)
    (nz : ∀ i, c i ≠ 0)
    (same : ∀ i x, B i (A i x) = A i (B i x) + c i • x)
    (other : ∀ i j, i ≠ j → ∀ x, B i (A j x) = A j (B i x))
    (comm : ∀ i j x, B i (B j x) = B j (B i x))
    (nil : ∀ i x, ∃ n : ℕ, (B i ^ n) x = 0)
    (finite : ∀ x, ∃ s : Finset ι, ∀ i, i ∉ s → B i x = 0)
    (S : Submodule ℂ M) (stable : ∀ i, ∀ x ∈ S, A i x ∈ S)
    (base : ∀ x, (∀ i, B i x = 0) → x ∈ S) : S = ⊤ := by
  classical
  suffices ∀ s : Finset ι, ∀ x, (∀ i, i ∉ s → B i x = 0) → x ∈ S by
    apply top_unique
    intro x _
    obtain ⟨s,h⟩ := finite x
    exact this s x h
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x h => base x (fun i => h i (by simp))
  | @insert i s _ ih =>
    intro x h
    let K := ⨅ j, ⨅ (_ : j ∉ insert i s), LinearMap.ker (B j)
    have iff (y : M) : y ∈ K ↔ ∀ j, j ∉ insert i s → B j y = 0 := by
      simp only [K,Submodule.mem_iInf,LinearMap.mem_ker]
    have a : ∀ y ∈ K, A i y ∈ K := by
      intro y hy
      apply (iff _).mpr
      intro j hj
      rw [other j i (fun eq => hj (by simp [eq])),(iff _).mp hy j hj,map_zero]
    have b : ∀ y ∈ K, B i y ∈ K := by
      intro y hy
      apply (iff _).mpr
      intro j hj
      rw [comm,(iff _).mp hy j hj,map_zero]
    obtain ⟨n,hn⟩ := nil i x
    have t := HeisSvN.mem_span_of_pow_eq_zero (A i) (B i) (c i) (nz i) (same i)
      K a b n x ((iff _).mpr h) hn
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
      {z | ∃ (k : ℕ) (y : M), y ∈ K ∧ B i y = 0 ∧ z = (A i ^ k) y} ≤ S) t
    rintro _ ⟨k,y,hy,zero,rfl⟩
    have m : y ∈ S := by
      apply ih
      intro j hj
      by_cases eq : j = i
      · exact eq.symm ▸ zero
      exact (iff y).mp hy j (by simp [eq,hj])
    induction k with
    | zero => simpa using m
    | succ k hk => rw [pow_succ',End.mul_apply]; exact stable i _ hk

#print axioms oscillator_span
end MonsterRoute.Canonical
