/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
import Normal
import VOA.AffineGeneral.LatticeV1Simple

/-! Modified from the ideal extraction in Leonardo Rastelli's
VOA/AffineGeneral/RootSpaceSimple.lean (LeanVOA v1.1, Apache 2.0,
see LeanVOA-LICENSE.txt). We drop connectedness, stop after finding
one root and its coroot, and rule out every nonzero abelian ideal.
This applies directly to the disconnected three-copy root system. -/
namespace MonsterRoute
open VOA VOA.AffineGeneral VOA.AffineGeneral.RootSpace Submodule
open LieAlgebra
section
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {R : Type*}
variable (e hb : R → L) (pair : R → R → ℂ)
theorem trivial_radical_of_roots [Fintype R] [DecidableEq R] [Nonempty R]
    (hspan : span ℂ (Set.range e ∪ Set.range hb) = ⊤)
    (he0 : ∀ β, e β ≠ 0)
    (hbe : ∀ α β, ⁅hb α, e β⁆ = pair α β • e β)
    (hhb : ∀ α β, ⁅hb α, hb β⁆ = 0)
    (hdiag : ∀ α, pair α α ≠ 0)
    (sep : ∀ α β, α ≠ β → ∃ γ, pair γ α ≠ pair γ β)
    (neg : R → R) (hneg : ∀ α, ∃ c : ℂ, c ≠ 0 ∧ ⁅e α, e (neg α)⁆ = c • hb α)
    (center : ∀ y ∈ span ℂ (Set.range hb), (∀ β, ⁅y, e β⁆ = 0) → y = 0)
    : HasTrivialRadical ℂ L := by
  apply (hasTrivialRadical_iff_no_abelian_ideals ℂ L).mpr
  intro I ab
  by_contra hI
  have hex : ∃ v ∈ I, v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hI
    ext v
    constructor
    · intro hv; exact (LieSubmodule.mem_bot v).mpr (hcon v hv)
    · intro hv; rw [(LieSubmodule.mem_bot v).mp hv]; exact I.zero_mem
  obtain ⟨x, hxI, hx0⟩ := hex
  -- Step 1: some root vector lies in `I`.
  have hroot : ∃ α, e α ∈ I := by
    have hxs : x ∈ span ℂ (Set.range e ∪ Set.range hb) := by rw [hspan]; trivial
    rw [span_union, mem_sup] at hxs
    obtain ⟨u, hu, y, hy, rfl⟩ := hxs
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases ha : ∃ α, a α ≠ 0
    · obtain ⟨α, hα⟩ := ha
      choose! g hg using sep
      let l : List (R × ℂ) :=
        (Finset.univ.erase α).toList.map fun β => (g α β, pair (g α β) β)
      let s : R → ℂ := fun β => (l.map fun p => pair p.1 β - p.2).prod
      have hs0 : ∀ β, β ≠ α → s β = 0 := by
        intro β hβ
        apply List.prod_eq_zero
        simp only [l, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_erase,
          Finset.mem_univ, and_true, Function.comp_apply]
        exact ⟨β, hβ, sub_self _⟩
      have hsα : s α ≠ 0 := by
        apply List.prod_ne_zero
        simp only [l, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_erase,
          Finset.mem_univ, and_true, Function.comp_apply, not_exists, not_and]
        intro β hβ h
        exact hg α β (Ne.symm hβ) (sub_eq_zero.mp h)
      -- `T = listOp l ∘ ad (hb α)` kills the Cartan part and every `e β`, `β ≠ α`.
      have hT : listOp hb l ⁅hb α, (∑ β, a β • e β) + y⁆ = (s α * pair α α * a α) • e α := by
        rw [lie_add, lie_eq_zero_of_mem_span hhb α hy, add_zero, lie_sum]
        simp only [lie_smul, hbe, smul_smul, map_sum, map_smul, listOp_e hbe]
        rw [Finset.sum_eq_single α]
        · congr 1; simp only [s]; ring
        · intro β _ hβ; rw [show (l.map fun p => pair p.1 β - p.2).prod = 0 from hs0 β hβ]; simp
        · simp
      have hmem := listOp_mem hb I l (I.lie_mem (x := hb α) hxI)
      rw [hT] at hmem
      refine ⟨α, ?_⟩
      have hc : s α * pair α α * a α ≠ 0 := mul_ne_zero (mul_ne_zero hsα (hdiag α)) hα
      have := I.smul_mem (s α * pair α α * a α)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · push Not at ha
      simp only [ha, zero_smul, Finset.sum_const_zero, zero_add] at hx0 hxI ⊢
      have : ∃ β, ⁅y, e β⁆ ≠ 0 := by
        by_contra h
        push Not at h
        exact hx0 (center y hy h)
      obtain ⟨β, hβ⟩ := this
      obtain ⟨c, hc⟩ := lie_mem_span_e hbe β hy
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hβ hc
      have hmem : ⁅y, e β⁆ ∈ I := by
        rw [← lie_skew]; exact I.neg_mem (I.lie_mem hxI)
      rw [hc] at hmem
      refine ⟨β, ?_⟩
      have := I.smul_mem c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  obtain ⟨α0, hα0⟩ := hroot
  have hhbmem : ∀ α, e α ∈ I → hb α ∈ I := by
    intro α hα
    obtain ⟨c, hc0, hc⟩ := hneg α
    have h1 : ⁅e α, e (neg α)⁆ ∈ I := by
      rw [← lie_skew]; exact I.neg_mem (I.lie_mem hα)
    rw [hc] at h1
    have := I.smul_mem c⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have z : ⁅hb α0,e α0⁆ = 0 := congrArg Subtype.val
    (show (⁅(⟨hb α0,hhbmem α0 hα0⟩ : I),(⟨e α0,hα0⟩ : I)⁆ : I) = 0 from
      trivial_lie_zero _ _ _ _)
  rw [hbe] at z
  exact smul_ne_zero (hdiag α0) (he0 α0) z
end

open VOA.AffineGeneral.LatticeLie VOA.LatGen VOA.CartanLattices Alcove

theorem root_generated_ss (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
    (gen : RootsGenerate L) [Nonempty (Root L pd)] :
    IsSemisimple ℂ (V1 L ev pd) := by
  classical
  have := finiteDimensional_V1 ev gen (hPos := pd)
  have := trivial_radical_of_roots (eV L ev pd) (hV L ev pd)
    (fun α β => ((L.form α.1 β.1 : ℤ) : ℂ))
    (span_eV_hV ev gen) (eV_ne_zero L ev pd) (hV_eV L ev pd) (hV_hV L ev pd)
    (fun α => by simp [root_form α]) (sep_roots gen) (Root.neg L pd)
    (fun α => ⟨_,LatGen.latticeCocycle_ne_zero L _ _,eV_eV_neg L ev pd α⟩)
    (center_hV ev gen)
  infer_instance

private theorem expand_blocks (x : Fin 3 → E) :
    x = ∑ i : Fin 3, ∑ j : Fin 8, (x i j) • (fun k : Fin 3 => if i = k then simple j else 0) := by
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single k]
  · simp only [ite_eq_left rfl]; exact (basis_sum (x k)).symm
  · intro i _ ne; simp [ne]
  · simp

theorem triple_gen : RootsGenerate triple := by
  let S := AddSubgroup.closure {v : triple.carrier | triple.form v v = 2}
  apply top_unique
  intro x _
  have part (i : Fin 3) (j : Fin 8) : block i (simple j) ∈ S :=
    AddSubgroup.subset_closure (block_norm i (data_simple j).1)
  have eq : x = ∑ i : Fin 3, ∑ j : Fin 8, (x i j) • block i (simple j) := expand_blocks x
  rw [eq]
  exact S.sum_mem (fun i _ => S.sum_mem (fun j _ => S.zsmul_mem (part i j) _))

theorem triple_ss : IsSemisimple ℂ Curr := by
  let pd := copies_pos e8_posDef 3
  have : Nonempty (Root triple pd) :=
    ⟨⟨block 0 (simple 0),(mem_normEq triple pd).mpr
      (block_norm 0 (data_simple 0).1)⟩⟩
  exact root_generated_ss triple (copies_even e8_even 3) pd triple_gen

theorem no_direct_quiet {A : Type} [AddCommGroup A] [Module ℂ A]
    {W : VertexOperatorAlgebra A} {g : Aut (start 3)}
    (pos : 0 < orderOf g) (e : ExtendsFixed g W) : W.grading 1 ≠ ⊥ :=
  semisimple_survives e pos triple_ss
    (lattice_current _ _ _ (by rw [e8_power_rank]; decide))

#print axioms triple_ss
#print axioms no_direct_quiet
end MonsterRoute
