import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Eliminate coordinates over a domain without dividing. If a family
of rows detects every nonzero column, it contains in its span a
nonzero multiple of each coordinate row. The multipliers remain in
the same ring, which will preserve convergence. -/
noncomputable section
namespace MonsterRoute.Heat
open Finset
open scoped BigOperators
set_option maxHeartbeats 850000

variable {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    (S : Submodule R (ι → R))
    (detect : ∀ w : ι → R, (∀ r ∈ S, r ⬝ᵥ w = 0) → w = 0)

include detect in
theorem supported (s : Finset ι) (w : ι → R)
    (van : ∀ r ∈ S, (∀ j ∈ s, r j = 0) → r ⬝ᵥ w = 0) :
    ∀ i ∉ s, w i = 0 := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    rw [detect w (fun r hr => van r hr (by simp))]
    simp
  | @insert j s hj ih =>
    obtain ⟨p,hp,zero,nz⟩ : ∃ p ∈ S, (∀ a ∈ s, p a = 0) ∧ p j ≠ 0 := by
      by_contra! h
      have t := ih (Pi.single j 1) (fun r hr z => by simpa using h r hr z) j hj
      simp at t
    have h := ih (p j • w - (p ⬝ᵥ w) • Pi.single j 1) (by
      intro r hr z
      have t := van (p j • r - r j • p) (S.sub_mem (S.smul_mem _ hr) (S.smul_mem _ hp)) (by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · simp [mul_comm]
        · simp [z a ha,zero a ha])
      rw [sub_dotProduct,smul_dotProduct,smul_dotProduct] at t
      simpa [dotProduct_sub,dotProduct_smul,mul_comm] using t)
    intro i hi
    have ne : i ≠ j := fun e => hi (e.symm ▸ mem_insert_self _ _)
    have t := h i (fun e => hi (mem_insert_of_mem e))
    simpa [Pi.single_eq_of_ne ne,nz] using t

include detect in
theorem isolate (i : ι) : ∃ d : R, d ≠ 0 ∧ Pi.single i d ∈ S := by
  let s := univ.erase i
  obtain ⟨p,hp,z,nz⟩ : ∃ p ∈ S, (∀ j ∈ s, p j = 0) ∧ p i ≠ 0 := by
    by_contra! h
    have t := supported S detect s (Pi.single i 1) (fun r hr z => by simpa using h r hr z) i
      (notMem_erase _ _)
    simp at t
  have e : Pi.single i (p i) = p := by
    funext j
    by_cases eq : j = i
    · simp [eq]
    · rw [Pi.single_eq_of_ne eq,z j (mem_erase.mpr ⟨eq,mem_univ _⟩)]
  exact ⟨p i,nz,e.symm ▸ hp⟩

include detect in
theorem isolate_any (v : ι → R) : ∃ d : R, d ≠ 0 ∧ d • v ∈ S := by
  choose a nz h using isolate S detect
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => nz i),?_⟩
  let c := fun i => (∏ j ∈ univ.erase i, a j) * v i
  have e : (∏ i, a i) • v = ∑ i, c i • Pi.single i (a i) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [c,← Finset.mul_prod_erase univ a (mem_univ j),mul_comm,mul_left_comm]
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  rw [e]
  exact S.sum_mem (fun i _ => S.smul_mem _ (h i))

omit [IsDomain R] [DecidableEq ι] in
theorem on_span {P : Set (ι → R)} {w : ι → R} (h : ∀ r ∈ P, r ⬝ᵥ w = 0) :
    ∀ r ∈ Submodule.span R P, r ⬝ᵥ w = 0 := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ a b => rw [add_dotProduct,a,b,add_zero]
  | smul _ _ _ a => rw [smul_dotProduct,a,smul_zero]

theorem eliminate (P : Set (ι → R)) (v u : ι → R)
    (h : ∀ w, v ⬝ᵥ w = 0 → (∀ r ∈ P, r ⬝ᵥ w = 0) → w = 0) :
    ∃ d c : R, d ≠ 0 ∧ d • u - c • v ∈ Submodule.span R P := by
  let T := Submodule.span R P ⊔ Submodule.span R {v}
  obtain ⟨d,nz,mem⟩ := isolate_any T (fun w van =>
    h w (van _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
      (fun r hr => van r (Submodule.mem_sup_left (Submodule.subset_span hr)))) u
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨d,c,nz,by rwa [← eq,add_sub_cancel_right]⟩

#print axioms eliminate
end MonsterRoute.Heat
