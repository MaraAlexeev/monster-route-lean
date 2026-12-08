import ModuleVacuum

/-! Simultaneous integral weights without a finite-dimensionality condition.
To isolate one summand in an invariant subspace, subtract another eigenvalue
from the operator. This reduces the number of summands by one. -/
noncomputable section
namespace MonsterRoute.Canonical
open Module
variable {M : Type} [AddCommGroup M] [Module ℂ M]

private theorem separate (D : End ℂ M) (K : Submodule ℂ M)
    (stable : ∀ x ∈ K, D x ∈ K) (s : Finset ℤ) (f : ℤ → M)
    (eig : ∀ i, D (f i) = (i : ℂ) • f i)
    (mem : ∑ i ∈ s, f i ∈ K) : ∀ i ∈ s, f i ∈ K := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    intro i hi
    by_cases single : ∀ j ∈ s, j = i
    · have eq : s = {i} := Finset.ext fun j => by
        simp only [Finset.mem_singleton]
        exact ⟨single j,fun e => e.symm ▸ hi⟩
      simpa [eq] using mem
    push Not at single
    obtain ⟨j,hj,ne⟩ := single
    let g := fun k : ℤ => ((k : ℂ) - j) • f k
    have e : ∀ k, D (g k) = (k : ℂ) • g k := by
      intro k
      simp only [g,map_smul,eig]
      exact smul_comm _ _ _
    have m : ∑ k ∈ s.erase j, g k ∈ K := by
      have t := K.sub_mem (stable _ mem) (K.smul_mem (j : ℂ) mem)
      rw [map_sum,Finset.smul_sum,← Finset.sum_sub_distrib] at t
      have a : ∑ k ∈ s, g k ∈ K := by simpa only [g,sub_smul,eig] using t
      rwa [← Finset.add_sum_erase s g hj,show g j = 0 by simp [g],zero_add] at a
    have t := ih _ (Finset.erase_ssubset hj) g e m i (Finset.mem_erase.mpr ⟨Ne.symm ne,hi⟩)
    have nz : (i : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ne)
    simpa only [g,smul_smul,inv_mul_cancel₀ nz,one_smul] using K.smul_mem ((i : ℂ) - j)⁻¹ t

theorem integral_decompose (D : End ℂ M)
    (total : (⨆ j : ℤ, D.eigenspace (j : ℂ)) = ⊤)
    (K S : Submodule ℂ M) (stable : ∀ x ∈ K, D x ∈ K)
    (each : ∀ j : ℤ, ∀ x ∈ K, D x = (j : ℂ) • x → x ∈ S) : K ≤ S := by
  intro x hx
  have t : x ∈ ⨆ j : ℤ, D.eigenspace (j : ℂ) := by rw [total]; trivial
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp t
  have e := fun i => End.mem_eigenspace_iff.mp (hf i)
  exact S.sum_mem fun i hi => each i _ (separate D K stable f.support f e hx i hi) (e i)

theorem joint_decompose {ι : Type} [Fintype ι] (D : ι → End ℂ M)
    (total : ∀ i, (⨆ j : ℤ, (D i).eigenspace (j : ℂ)) = ⊤)
    (comm : ∀ i j x, D i (D j x) = D j (D i x))
    (K S : Submodule ℂ M) (stable : ∀ i, ∀ x ∈ K, D i x ∈ K)
    (each : ∀ w : ι → ℤ, ∀ x ∈ K, (∀ i, D i x = (w i : ℂ) • x) → x ∈ S) : K ≤ S := by
  classical
  suffices ∀ s : Finset ι, ∀ w : ι → ℤ, ∀ x ∈ K,
      (∀ i, i ∉ s → D i x = (w i : ℂ) • x) → x ∈ S from
    fun x hx => this Finset.univ 0 x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun w x hx e => each w x hx (fun i => e i (by simp))
  | @insert i s _ ih =>
    intro w x hx e
    let P := K ⊓ ⨅ j, ⨅ (_ : j ∉ insert i s), (D j).eigenspace (w j : ℂ)
    have iff (y : M) : y ∈ P ↔ y ∈ K ∧ ∀ j, j ∉ insert i s → D j y = (w j : ℂ) • y := by
      simp only [P,Submodule.mem_inf,Submodule.mem_iInf,End.mem_eigenspace_iff]
    refine integral_decompose (D i) (total i) P S ?_ ?_ ((iff x).mpr ⟨hx,e⟩)
    · intro y hy
      obtain ⟨a,b⟩ := (iff y).mp hy
      refine (iff _).mpr ⟨stable i y a,fun j hj => ?_⟩
      rw [comm,b j hj,map_smul]
    · intro n y hy h
      obtain ⟨a,b⟩ := (iff y).mp hy
      apply ih (Function.update w i n) y a
      intro j hj
      by_cases eq : j = i
      · simpa [eq] using h
      rw [Function.update_of_ne eq]
      exact b j (by simp [eq,hj])

#print axioms joint_decompose
end MonsterRoute.Canonical
