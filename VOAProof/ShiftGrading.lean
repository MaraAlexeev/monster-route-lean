import FockCriterion
import VOA.Moonshine.LatticeGradedDim

/-! Grade the whole shifted Fock space before choosing any twisted
fields. The oscillator degree and the squared shifted momentum give
a finite fibre over each energy. The direct sum argument follows
LeanVOA's lattice module grading, here with fractional momenta. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices Module

abbrev Index := ℤ × triple.carrier

def energy (j : ℕ) (p : Index) : ℂ := (ticks j p.2 p.1.toNat : ℂ) / 30

def fibre (j : ℕ) (w : ℂ) : Set Index := {p | 0 ≤ p.1 ∧ energy j p = w}

theorem finite_fibre (j : ℕ) (w : ℂ) : (fibre j w).Finite := by
  rcases (fibre j w).eq_empty_or_nonempty with z|⟨p,hp⟩
  · rw [z]; exact Set.finite_empty
  let b := 60 * ticks j p.2 p.1.toNat
  have inj : Function.Injective (fun x => num x j) := by
    intro x y e
    exact smul_right_injective _ (by decide : (30:ℤ) ≠ 0) (add_right_cancel e)
  have fin := (IntegralLattice.boundedFinite triple (copies_pos e8_posDef 3) b).preimage
    (Set.injOn_of_injective inj)
  refine ((Set.finite_Icc (0:ℤ) b).prod fin).subset ?_
  rintro ⟨d,x⟩ ⟨hd,e⟩
  have t : ticks j x d.toNat = ticks j p.2 p.1.toNat := by
    have q := e.trans hp.2.symm
    unfold energy at q
    exact (Int.cast_injective (α := ℂ)) ((div_left_inj' (by norm_num : (30:ℂ) ≠ 0)).mp q)
  have nn : 0 ≤ F (num x j) (num x j) := by
    by_cases h : num x j = 0
    · simp [h]
    exact (copies_pos e8_posDef 3 _ h).le
  have a := ticks_exact j x d.toNat
  change 0 ≤ d at hd
  change (0 ≤ d ∧ d ≤ b) ∧ F (num x j) (num x j) ≤ b
  unfold b
  omega

def shiftedGrade (j : ℕ) (w : ℂ) : Submodule ℂ FockSpace :=
  ⨆ p ∈ fibre j w, bigradα triple p

theorem grade_finite (j : ℕ) (w : ℂ) : FiniteDimensional ℂ (shiftedGrade j w) := by
  rw [shiftedGrade,← iSup_subtype'']
  have : Finite (fibre j w) := finite_fibre j w
  infer_instance

theorem grade_internal (j : ℕ) : DirectSum.IsInternal (shiftedGrade j) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro w
    have le : (⨆ z : ℂ, ⨆ (_ : z ≠ w), shiftedGrade j z) ≤
        ⨆ p ∈ (fibre j w)ᶜ, bigradα triple p := by
      refine iSup_le fun z => iSup_le fun ne => iSup_le fun p => iSup_le fun hz => ?_
      exact le_biSup _ (show p ∈ (fibre j w)ᶜ from fun hw => ne (hz.2.symm.trans hw.2))
    apply Disjoint.mono_right le
    exact iSupIndep.disjoint_biSup_biSup' (bigradα_iSupIndep triple)
      disjoint_compl_right (finite_fibre j w)
  · rw [eq_top_iff,← bigradα_iSup_eq_top triple]
    refine iSup_le fun p => ?_
    rcases lt_or_ge p.1 0 with neg|nn
    · rw [show p = (p.1,p.2) from rfl,bigradα_eq_bot_of_neg triple p.2 neg]
      exact bot_le
    exact le_trans (le_biSup (bigradα triple) (show p ∈ fibre j (energy j p) from ⟨nn,rfl⟩))
      (le_iSup (shiftedGrade j) _)

theorem grade_support (j : ℕ) : WeightSupport j (shiftedGrade j) := by
  intro w v hv x hx
  by_contra bad
  have le : shiftedGrade j w ≤ LinearMap.ker (coordEα triple x) := by
    refine iSup_le fun p => iSup_le fun hp => ?_
    have ne : x ≠ p.2 := fun e => bad ⟨p.1.toNat,by rw [e]; exact hp.2.symm⟩
    intro y hy
    obtain ⟨q,rfl⟩ := bigradα_le_chargeSec triple p.1 p.2 hy
    rw [LinearMap.mem_ker,mkEα_apply,coordEα_apply,ite_eq_right ne]
  exact hx (le hv)

theorem grade_positive {j : ℕ} (pos : 0 < j) (lt : j < 30) (w : ℂ)
    (ne : shiftedGrade j w ≠ ⊥) : 0 < w.re := by
  have ex : (fibre j w).Nonempty := by
    by_contra e
    exact ne (le_bot_iff.mp (iSup_le fun p => iSup_le fun hp => (e ⟨p,hp⟩).elim))
  obtain ⟨p,_,rfl⟩ := ex
  have t := ticks_pos pos lt p.2 p.1.toNat
  have e : energy j p = (((ticks j p.2 p.1.toNat : ℝ) / 30 : ℝ) : ℂ) := by simp [energy]
  rw [e,Complex.ofReal_re]
  positivity

#print axioms grade_internal
#print axioms grade_finite
#print axioms grade_support
#print axioms grade_positive
end MonsterRoute.Neighbour
