import MirrorVacuum
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import VOA.Huang.FusionTop
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The ordinary grading on a tensor restriction is automatic.
The lowest-weight condition on the first factor and nonnegative
lattice energies leave finitely many tensor weights in each sum. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Grades
open VOA Module TensorProduct
open VOA.Classification.COne VOA.Classification.COne.LatMod
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {M : Type} [AddCommGroup M] [Module ℂ M]
    (L : ZMod n → LWModule U.V) (p : ZMod n → ℤ)
    (D : Packet (fun i => (L i).carrier) M) (E : End ℂ M)

abbrev lat (i : ZMod n) := latticeModule n (NeZero.pos n) (p i)

theorem nonnegative {i β} (h : (lat p i).weight β ≠ ⊥) : 0 ≤ β.re := by
  obtain ⟨w,z,rfl⟩ := latticeModule_weight_ne_bot n (NeZero.pos n) (p i) h
  rw [Complex.ofReal_re]
  positivity

def Acts : Prop :=
  ∀ i α β u v, u ∈ (L i).isMod.weight α → v ∈ (lat p i).weight β →
    E (D.inc i (u ⊗ₜ[ℂ] v)) = (α+β) • D.inc i (u ⊗ₜ[ℂ] v)

theorem by_weights (P : M → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (one : ∀ i α β u v, u ∈ (L i).isMod.weight α → v ∈ (lat p i).weight β →
      P (D.inc i (u ⊗ₜ[ℂ] v))) : ∀ z, P z := by
  refine D.by_tensor P zero add ?_
  intro i u v
  induction u using VOA.Huang.FusionTop.induction_weight (A₁ := (L i).isMod) with
  | h0 => simpa using zero
  | hadd x y a b => rw [TensorProduct.add_tmul,map_add];exact add _ _ a b
  | hhom α u hu =>
    induction v using VOA.Huang.FusionTop.induction_weight (A₁ := lat p i) with
    | h0 => simpa using zero
    | hadd x y a b => rw [TensorProduct.tmul_add,map_add];exact add _ _ a b
    | hhom β v hv => exact one i α β u v hu hv

variable (h : Acts (U := U) L p D E)
include h

theorem internal : DirectSum.IsInternal E.eigenspace := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨E.eigenspaces_iSupIndep,eq_top_iff.mpr fun z _ => ?_⟩
  exact by_weights L p D (fun x => x ∈ ⨆ a, E.eigenspace a) (zero_mem _)
    (fun _ _ => add_mem) (fun i α β u v a b =>
      (le_iSup E.eigenspace (α+β)) (End.mem_eigenspace_iff.mpr (h i α β u v a b))) z

theorem generated (w : ℂ) (S : Submodule ℂ M)
    (test : ∀ i α β u v, u ∈ (L i).isMod.weight α → v ∈ (lat p i).weight β →
      u ≠ 0 → v ≠ 0 → α+β = w → D.inc i (u ⊗ₜ[ℂ] v) ∈ S) :
    E.eigenspace w ≤ S := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition E.eigenspace (internal L p D E h)
  let P := ((E.eigenspace w).subtype.comp (DirectSum.component ℂ ℂ (fun a => E.eigenspace a) w)).comp
    (DirectSum.decomposeLinearEquiv E.eigenspace).toLinearMap
  have all (x) : P x ∈ S := by
    refine by_weights L p D (fun y => P y ∈ S) (by simp)
      (fun _ _ a b => by rw [map_add];exact S.add_mem a b) ?_ x
    intro i α β u v a b
    by_cases z : u = 0
    · simp [z]
    by_cases t : v = 0
    · simp [t]
    have m := End.mem_eigenspace_iff.mpr (h i α β u v a b)
    by_cases e : α+β = w
    · subst w
      exact (show P _ = D.inc i (u ⊗ₜ[ℂ] v) from
        DirectSum.decompose_of_mem_same E.eigenspace m).symm ▸ test i α β u v a b z t rfl
    have y : P (D.inc i (u ⊗ₜ[ℂ] v)) = 0 := DirectSum.decompose_of_mem_ne E.eigenspace m e
    rw [y]
    exact S.zero_mem
  intro x mx
  have e : P x = x := DirectSum.decompose_of_mem_same E.eigenspace mx
  exact e ▸ all x

theorem lower : ∃ b : ℝ, ∀ w, E.eigenspace w ≠ ⊥ → b ≤ w.re := by
  obtain ⟨b,t⟩ := (Set.finite_range (fun i => (L i).h.re)).bddBelow
  refine ⟨b,fun w nz => le_of_not_gt fun low => nz (eq_bot_iff.mpr ?_)⟩
  refine generated L p D E h w ⊥ ?_
  intro i α β u v a m nu nv e
  obtain ⟨k,rfl⟩ := (L i).isLow α (fun z => nu (by rwa [z,Submodule.mem_bot] at a))
  have l := nonnegative p (i := i) (β := β) (fun z => nv (by rwa [z,Submodule.mem_bot] at m))
  have g := t (show (L i).h.re ∈ Set.range _ from ⟨i,rfl⟩)
  rw [← e,Complex.add_re,Complex.add_re,Complex.natCast_re] at low
  linarith

def part (w : ℂ) (i : ZMod n) (k : ℕ) :=
  (D.inc i).comp (TensorProduct.map ((L i).isMod.weight ((L i).h+k)).subtype
    ((lat p i).weight (w-((L i).h+k))).subtype)

theorem finite (w : ℂ) : FiniteDimensional ℂ (E.eigenspace w) := by
  let bound (i : ZMod n) := ⌊(w-(L i).h).re⌋₊ + 1
  let S (i) (k : Fin (bound i)) := LinearMap.range (part L p D w i k)
  have : ∀ i k, FiniteDimensional ℂ (S i k) := by
    intro i k
    let := (L i).isMod.finrank ((L i).h+k.val)
    let := (lat p i).finrank (w-((L i).h+k.val))
    unfold S part
    infer_instance
  have sub : E.eigenspace w ≤ ⨆ i, ⨆ k, S i k := by
    refine generated L p D E h w _ ?_
    intro i α β u v a m nu nv e
    obtain ⟨k,rfl⟩ := (L i).isLow α (fun z => nu (by rwa [z,Submodule.mem_bot] at a))
    have l := nonnegative p (i := i) (β := β) (fun z => nv (by rwa [z,Submodule.mem_bot] at m))
    have b : (k:ℝ) ≤ (w-(L i).h).re := by
      rw [← e,Complex.sub_re,Complex.add_re,Complex.add_re,Complex.natCast_re]
      linarith
    let j : Fin (bound i) := ⟨k,Nat.lt_succ_of_le (Nat.le_floor b)⟩
    have d : v ∈ (lat p i).weight (w-((L i).h+k)) := by rw [← e,add_sub_cancel_left];exact m
    apply (le_iSup (fun i => ⨆ k, S i k) i)
    apply (le_iSup (S i) j)
    refine ⟨(⟨u,a⟩ ⊗ₜ[ℂ] ⟨v,d⟩),?_⟩
    rw [part,LinearMap.comp_apply,TensorProduct.map_tmul]
    rfl
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

#print axioms internal
#print axioms lower
#print axioms finite
end MonsterRoute.Reflection.Single.Grades
end
