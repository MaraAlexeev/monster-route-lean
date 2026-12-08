import TailPhases
import VOA.Modularity.GNProp8Closure

/-! Uniform truncation on each generator bounds the grades detected
by a whole family of functionals, by strict-decrease spanning. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1400000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

private theorem weight (d : StrictSpanning V) (m w : ℕ) (wt : ∀ i, d.wt i ≤ w)
    (l : List (Fin d.g × ℕ)) (sm : ∀ p ∈ l, p.2 ≤ m) :
    ∃ k : ℤ, k ≤ ((l.length * (w+m) : ℕ) : ℤ) ∧ modeWord V d.gen l V.vacuum ∈ V.grading k := by
  induction l with
  | nil => exact ⟨0,by simp,V.vacuum_mem_grading_zero⟩
  | cons p l ih =>
    obtain ⟨k,a,h⟩ := ih (fun q t => sm q (List.mem_cons_of_mem _ t))
    refine ⟨_,?_,V.smul_mem_grading (d.gen_mem p.1) h (-(p.2:ℤ))⟩
    have := sm p List.mem_cons_self
    have := wt p.1
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem uniform {S : Set (Dual ℂ A)} (finite : C2Cofinite V) (all : space V S 0 = ⊤) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ x ∈ V.grading n, ∀ f ∈ S, f x = 0 := by
  let d := strictSpanning_of_C2Cofinite V finite
  have h (i : Fin d.g) : ∃ t : ℤ, ∀ f ∈ S, bounded V f 0 t (d.gen i) :=
    show d.gen i ∈ space V S 0 by rw [all];trivial
  choose t bound using h
  let m := Finset.univ.sup (fun i => (-(t i)).toNat)
  let w := Finset.univ.sup d.wt
  have wt (i) : d.wt i ≤ w := Finset.le_sup (Finset.mem_univ _)
  refine ⟨m*(w+m)+1,fun n big x hx f hf => ?_⟩
  have k : x ∈ (⊤ : Submodule ℂ A) := trivial
  rw [d.spans] at k
  suffices f (piHom V n x) = 0 by rwa [piHom_of_mem V hx] at this
  clear hx
  induction k using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,add_zero]
  | smul c _ _ a => rw [map_smul,map_smul,a,smul_zero]
  | mem x e =>
    obtain ⟨l,dec,rfl⟩ := e
    by_cases sm : ∀ p ∈ l, p.2 ≤ m
    · obtain ⟨k,b,h⟩ := weight d m w wt l sm
      have le := Nat.mul_le_mul_right (w+m) (strictDec_length_le l dec m sm)
      rw [piHom_of_mem_ne V (by omega) h,map_zero]
    cases l with
    | nil => simp at sm
    | cons p l =>
      have lt : m < p.2 := by
        by_contra! small
        apply sm
        intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · exact small
        exact (List.pairwise_cons.mp dec.1).1 q h |>.le.trans small
      obtain ⟨k,h⟩ := modeWord_homog V d.gen_mem (p::l)
      by_cases e : k = n
      · subst k
        rw [piHom_of_mem V h,modeWord]
        have l1 : (-t p.1).toNat ≤ m := Finset.le_sup (f := fun i => (-(t i)).toNat) (Finset.mem_univ p.1)
        have r := bound p.1 f hf (-(p.2:ℤ)) (by omega) (modeWord V d.gen l V.vacuum)
        rw [zero _ (mode_ends _ _ _ _)] at r
        simpa only [Nat.cast_zero,add_zero] using r
      rw [piHom_of_mem_ne V e h,map_zero]

#print axioms uniform
end MonsterRoute.CyclicFinite
