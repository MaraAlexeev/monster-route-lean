import ShiftGrading
import Membership
import VOA.Moonshine.HeisenbergTwistedModuleDefect

/-! Build a graded irreducible twisted module from fractional fields.
In the usual shift formula every positive correction lowers oscillator
degree. This triangularity lets us recover stability under the original
lattice modes one degree at a time. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.Moonshine Module Canonical

abbrev Fields := FockSpace →ₗ[ℂ] (ℤ → End ℂ FockSpace)

/-- At the shifted index, the original mode is the leading term.
The lower terms can depend on the input state and mode. -/
def Triangular (j : ℕ) (Y : Fields) : Prop :=
  ∀ (p : Index), 0 ≤ p.1 → ∀ a ∈ bigradα triple p, ∀ n : ℤ,
    ∃ c : ℕ → FockSpace,
      (∀ l : ℕ, l < p.1.toNat → c l ∈ bigradα triple (p.1-(l+1:ℕ),p.2)) ∧
      ∀ x, Y a (30*n-j*F diagonal p.2) x = (start 3).smul a n x +
        ∑ l ∈ Finset.range p.1.toNat, (start 3).smul (c l) (n-(l+1:ℕ)) x

theorem irreducible_of_triangular {j : ℕ} {Y : Fields} (tri : Triangular j Y)
    (S : Submodule ℂ FockSpace) (stable : ∀ a k x, x ∈ S → Y a k x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  apply (start_strongFinite 3).simple.2
  intro a x n hx
  have step (b : ℕ) : ∀ p : Index, p.1 < b → ∀ u ∈ bigradα triple p,
      ∀ m, (start 3).smul u m x ∈ S := by
    induction b with
    | zero =>
      intro p neg u hu m
      rw [show p = (p.1,p.2) from rfl,bigradα_eq_bot_of_neg triple p.2 (by omega),
        Submodule.mem_bot] at hu
      rw [hu,PreVertexAlgebra.smul_zero_left]
      exact S.zero_mem
    | succ b ih =>
      intro p lt u hu m
      rcases lt_or_ge p.1 0 with neg|nn
      · exact ih p (by omega) u hu m
      obtain ⟨c,hc,e⟩ := tri p nn u hu m
      have t := stable u (30*m-j*F diagonal p.2) x hx
      rw [e] at t
      have low : (∑ l ∈ Finset.range p.1.toNat, (start 3).smul (c l) (m-(l+1:ℕ)) x) ∈ S := by
        refine S.sum_mem fun l hl => ?_
        exact ih (p.1-(l+1:ℕ),p.2) (by simp only; omega) _ (hc l (Finset.mem_range.mp hl)) _
      simpa using S.sub_mem t low
  have all : a ∈ ⨆ p, bigradα triple p := by rw [bigradα_iSup_eq_top]; trivial
  change (start 3).smul a n x ∈ S
  induction all using Submodule.iSup_induction' with
  | mem p u hu => exact step (p.1.toNat+1) p (by omega) u hu n
  | zero => rw [PreVertexAlgebra.smul_zero_left]; exact S.zero_mem
  | add _ _ _ _ h k => rw [PreVertexAlgebra.smul_add_left]; exact S.add_mem h k

structure Laws (i : ℕ) (Y : Fields) : Prop where
  vacuum : ∀ k : ℤ, Y (start 3).vacuum k = if k = -30 then 1 else 0
  trunc : ∀ u x, ∃ K : ℤ, ∀ k ≥ K, Y u k x = 0
  support : ∀ (j : ℕ) (u : FockSpace), u ∈ (principalShift ^ i).twistedEigenspace 30 j →
    ∀ k : ℤ, (k+j) % 30 ≠ 0 → Y u k = 0
  jacobi : TwistedJacobi (principalShift ^ i) 30 Y
  diagonal_action : ∀ p : Index, 0 ≤ p.1 → ∀ x ∈ bigradα triple p,
    Y (start 3).conformalVector 30 x = energy (30-i) p • x
  triangular : Triangular (30-i) Y

def Laws.twist {i : ℕ} {Y : Fields} (h : Laws i Y) (pos : 0 < i) (lt : i < 30) :
    TwistedModule (principalShift ^ i) 30 FockSpace where
  YM := Y
  vacuum_YM := by simpa using h.vacuum
  truncation := h.trunc
  support := by simpa using h.support
  jacobi := h.jacobi
  weight := shiftedGrade (30-i)
  isInternal := grade_internal _
  L0_weight := by
    intro w x hx
    let B := Y (start 3).conformalVector 30 - w • (LinearMap.id : End ℂ FockSpace)
    have le : shiftedGrade (30-i) w ≤ LinearMap.ker B := by
      refine iSup_le fun p => iSup_le fun hp => ?_
      intro v hv
      rw [LinearMap.mem_ker]
      simp only [B,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        h.diagonal_action p hp.1 v hv,hp.2,sub_self]
    exact sub_eq_zero.mp (show Y (start 3).conformalVector 30 x - w • x = 0 from le hx)
  finrank := grade_finite _
  boundedBelow := ⟨0,fun w ne => (grade_positive (j := 30-i) (by omega) (by omega) w ne).le⟩

theorem shift_of_fields (h : ∀ i : ℕ, 0 < i → i < 30 →
    ∃ (Y : Fields) (p : LatModuleGen leech →ₗ[ℂ] FockSpace),
      Laws i Y ∧
      (∃ c : ℂ, ∀ x v, coordEα triple x (Y H 0 v) =
        ((F diagonal x : ℂ) + c) • coordEα triple x v) ∧
      (∀ u j x, p (leechVOA.smul (shiftEmbedding.f u) j x) = Y u.val (30*j) (p x)) ∧
      (∀ x, p (leechDual x) = ((zeta : ℂ)⁻¹)^i • p x) ∧
      (∀ x, leechDual x = ((zeta : ℂ)⁻¹)^i • x → p x = 0 → x = 0) ∧
      LinearMap.range p = glued (30-i)) : ShiftSectors := by
  apply shift_of_fock
  intro i pos lt
  obtain ⟨Y,p,l,z,r⟩ := h i pos lt
  exact ⟨l.twist pos lt,p,irreducible_of_triangular l.triangular,z,grade_support _,r⟩

#print axioms irreducible_of_triangular
#print axioms Laws.twist
#print axioms shift_of_fields
end MonsterRoute.Neighbour
