import TraceSeparation
import FiniteTargets

/-! For a fixed source there is one cutoff for all orders. For a
particular symmetry, compare the traces on a basis of the fixed
states below that cutoff. These finitely many numbers determine the
whole irreducible twist and hence any extension that uses it. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {N : ℕ}

variable (g : Aut V)

def fixedRow (d : ℕ) : Submodule ℂ A := V.grading d ⊓ part g 1

instance rowFinite (d : ℕ) : FiniteDimensional ℂ (fixedRow g d) := by
  have := V.finrank d
  exact FiniteDimensional.of_injective (Submodule.inclusion
    (show fixedRow g d ≤ V.grading d from inf_le_left)) (Submodule.inclusion_injective _)

abbrev Tests (K : ℕ) := Σ d : Fin K, Fin (finrank ℂ (fixedRow g d.val))

def readings {K : ℕ} (s : Sample g N) (i : Tests g K) : ℂ :=
  s.groundTrace i.1.val (Module.finBasis ℂ (fixedRow g i.1.val) i.2).val

variable {g}
theorem same_tests (pos : 0 < N) (per : g^N = 1) {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → V.grading d ≤ O₂ V)
    (s t : Sample g N) (agree : readings g (K := K) s = readings g t) : Same s t := by
  apply same_fixed s t pos per cut
  intro d lo hi u hu fix
  let i : Fin K := ⟨d.toNat,by omega⟩
  have e : (i.val:ℤ) = d := Int.toNat_of_nonneg lo
  rw [← e] at hu ⊢
  let W := fixedRow g i.val
  obtain ⟨F,eq⟩ := trace_difference s t i.val
  let L := F.comp W.subtype
  have zero : L = 0 := by
    apply (Module.finBasis ℂ W).ext
    intro j
    exact (eq _).trans (sub_eq_zero.mpr (congrFun agree ⟨i,j⟩))
  have h : u ∈ W := ⟨hu,mem.mpr (by rw [one_smul,fix])⟩
  exact sub_eq_zero.mp ((eq _).symm.trans
    (show L ⟨u,h⟩ = 0 by rw [zero]; rfl))

/-- Equal readings determine a common destination. This uses no
hypothesis about the currents of either source or destination. -/
theorem target_tests (pos : 0 < N) (per : g^N = 1) {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → V.grading d ≤ O₂ V)
    (s t : Sample g N) (agree : readings g (K := K) s = readings g t)
    {Y Z : Obj} (hy : Good Y) (hz : Good Z)
    (p : usesFirst s.twist Y) (q : usesFirst t.twist Z) : point Y = point Z :=
  same_target (same_tests pos per cut s t agree) hy hz p q

theorem common_cutoff (cof : C2Cofinite V) :
    ∃ K : ℕ, ∀ (g : Aut V) (N : ℕ), 0 < N → g^N = 1 →
      ∀ s t : Sample g N, readings g (K := K) s = readings g t → Same s t := by
  obtain ⟨K,cut⟩ := exists_grading_le_O₂ V cof
  exact ⟨K,fun _ _ pos per => same_tests pos per cut⟩

#print axioms same_tests
#print axioms target_tests
#print axioms common_cutoff
#check common_cutoff
end MonsterRoute.Fractional
