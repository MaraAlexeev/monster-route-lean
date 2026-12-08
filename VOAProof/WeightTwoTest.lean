import FrameCover
import TrialityCover
import MoonZhu

/-! The entire Zhu dimension calculation reduces to weight two.
Vanishing in weight two itself remains to be proved. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16

theorem all_scalar (h : Two) : scalar VnatVOA = ⊤ := by
  apply triality_cover
  intro j x
  have e : (scalar VnatVOA).comap j.f = ⊤ :=
    lattice_cover _ fun i y => frame_scalar h (j.comp i) y
  exact show x ∈ (scalar VnatVOA).comap j.f by rw [e]; trivial

theorem dimension_two_iff :
    Module.finrank ℂ (VOA.A VnatVOA) = 1 ↔ Two := by
  constructor
  · exact fun d => (dimension_iff VnatVOA_vacuum_ne_zero).mp d 2 (by decide)
  intro h
  have ne : mk VnatVOA VnatVOA.vacuum ≠ 0 := by
    intro z
    have m := (mk_eq_zero_iff VnatVOA).mp z
    have hv : VnatVOA.vacuum ∈ Omega (adjointWeakModule VnatVOA) := by
      intro k u hu i le
      rcases lt_or_ge k 0 with neg|nn
      · rw [VnatVOA.positivity _ neg,Submodule.mem_bot] at hu
        simp [hu]
      exact (VnatVOA.creation u).2 i (by omega)
    have t := O_annihilates_Omega (adjointWeakModule VnatVOA) m hv
    rw [oLevW_homogeneous _ _ VnatVOA.vacuum_mem] at t
    exact VnatVOA_vacuum_ne_zero ((VnatVOA.creation VnatVOA.vacuum).1.symm.trans t)
  apply (finrank_eq_one_iff_of_nonzero' _ ne).mpr
  intro y
  obtain ⟨x,rfl⟩ := (O VnatVOA).mkQ_surjective y
  exact (scalar_iff (V := VnatVOA) x).mp (by rw [all_scalar h]; trivial)

theorem moon_of_two (h : VnatVOA.grading 2 ≤ O VnatVOA) : ModuleInputs :=
  moon_of_dimension (dimension_two_iff.mpr h)

theorem route_of_two {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : VnatVOA.grading 2 ≤ O VnatVOA) (shift : ShiftSectors)
    (id : QuietIdentifications) (coords : Coordinates) : Goal G :=
  route iso (moon_of_two h) shift id coords

#print axioms dimension_two_iff
#check dimension_two_iff
#print axioms moon_of_two
#check moon_of_two
#print axioms route_of_two
#check route_of_two
end MonsterRoute.Canonical.ZhuTest
