import Classes
import VOA.Modules.ZhuBijection
import VOA.Core.DeformationLiftedModes
import Mathlib.Algebra.Field.ZMod

/-! The coefficients of the normalized characters are actual weight-space
dimensions. The hypotheses here concern individual modules and the two
embeddings into quiet endpoints. No modular identity is used. -/
noncomputable section
namespace MonsterRoute.Torsion
open VOA Module
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime]
abbrev Table (p : ℕ) := ZMod p → ZMod p → ℤ → ℕ

structure Grades (d : Table p) : Prop where
  residue : ∀ a j i, d a j i ≠ 0 → (i : ZMod p) = a*j
  vacuum : ∀ a j (i : ℤ), i ≤ -(p : ℤ) →
    d a j i = if a = 0 ∧ j = 0 ∧ i = -(p : ℤ) then 1 else 0
  quiet : ∀ a j, a = 0 ∨ j = 0 → d a j 0 = 0


variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

def level (p : ℕ) (i : ℤ) := 1 + (i : ℂ)/p

def dimensions (L : ZMod p × ZMod p → LWModule U) : Table p :=
  fun a j i => finrank ℂ ((L (a,j)).isMod.weight (level p i))

structure Spectrum (L : ZMod p × ZMod p → LWModule U) : Prop where
  residue : ∀ a j w, (L (a,j)).isMod.weight w ≠ ⊥ →
    ∃ k : ℤ, w = ((a*j).val : ℂ)/p + k
  positive : ∀ a j w, (L (a,j)).isMod.weight w ≠ ⊥ → w.re ≤ 0 → a = 0 ∧ j = 0 ∧ w = 0
  unit : finrank ℂ ((L (0,0)).isMod.weight 0) = 1

theorem index_residue (i : ℤ) (b : ZMod p) (k : ℤ)
    (eq : level p i = (b.val:ℂ)/p + k) : (i : ZMod p) = b := by
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  unfold level at eq
  have e : (p:ℂ)+i = (b.val:ℂ)+k*p := by
    field_simp at eq
    linear_combination eq
  have z : (p:ℤ)+i = (b.val:ℤ)+k*p := by exact_mod_cast e
  simpa using congrArg (fun n : ℤ => (n : ZMod p)) z

theorem level_vacuum : level p (-(p : ℤ)) = 0 := by
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  simp [level,nz]

theorem level_le {i : ℤ} (lo : i ≤ -(p : ℤ)) :
    (level p i).re ≤ 0 ∧ (level p i = 0 → i = -(p:ℤ)) := by
  have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  have e : (level p i).re = 1 + (i:ℝ)/p := by
    rw [show level p i = ((1 + (i:ℝ)/p : ℝ) : ℂ) by simp [level], Complex.ofReal_re]
  have le : (i:ℝ) ≤ -(p:ℝ) := by exact_mod_cast lo
  constructor
  · rw [e]
    have := (div_le_iff₀ pos).mpr (show (i:ℝ) ≤ -1*p by linarith)
    linarith
  · intro eq
    rw [eq,Complex.zero_re] at e
    have h := (div_eq_iff pos.ne').mp (show (i:ℝ)/p = -1 by linarith)
    rw [neg_one_mul] at h
    exact_mod_cast h

variable {L : ZMod p × ZMod p → LWModule U}

theorem Spectrum.grades (s : Spectrum L)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥) :
    Grades (dimensions L) := by
  constructor
  · intro a j i ne
    obtain ⟨k,hk⟩ := s.residue a j (level p i) (by
      intro e
      apply ne
      rw [dimensions,e,finrank_bot])
    exact index_residue i (a*j) k hk
  · intro a j i lo
    split
    · rename_i h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rw [dimensions,level_vacuum]
      exact s.unit
    · rename_i h
      have empty : (L (a,j)).isMod.weight (level p i) = ⊥ := by
          by_contra ne
          obtain ⟨a0,j0,e⟩ := s.positive a j _ ne (level_le lo).1
          exact h ⟨a0,j0,(level_le lo).2 e⟩
      rw [dimensions,empty,finrank_bot]
  · intro a j axis
    rw [dimensions,show level p 0 = 1 by simp [level],quiet a j axis,finrank_bot]

theorem quiet_of_embedding {B : Type} [AddCommGroup B] [Module ℂ B]
    {W : VertexOperatorAlgebra B} (q : W.grading 1 = ⊥) (J : Inclusion U W)
    (M : LWModule U) (f : M.carrier →ₗ[ℂ] B) (inj : Function.Injective f)
    (act : ∀ u k v, f (mode (M.isMod.YM u) k v) = W.smul (J.f u) k (f v)) :
    M.isMod.weight 1 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have h : f v ∈ W.grading 1 := by
    rw [Deform.grading_eq_L_zero_eigenspace,End.mem_eigenspace_iff,Int.cast_one]
    change W.smul W.conformalVector 1 (f v) = _
    rw [← J.conformal, ← act, M.isMod.L0_weight _ _ hv, map_smul]
  rw [q,Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact inj (h.trans (map_zero f).symm)

#print axioms Spectrum.grades
#print axioms quiet_of_embedding
end MonsterRoute.Torsion
