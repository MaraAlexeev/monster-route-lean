import InversionEdge
import VOA.Classification.COne.LatticeSimple
import VOA.Classification.COne.LatticeC2
import StartSemisimple

noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster VOA.LatGen VOA.CartanLattices
open VOA.Classification.COne

abbrev startAt (m : ℕ) := point (pack (start m))
abbrev leechPoint := point (pack leechVOA)
abbrev moonPoint := point (pack VnatVOA)

theorem lattice_strongFinite (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef) :
    StronglyFinite (latticeVOAGen L ev pd) :=
  ⟨latticeVOAGen_isSimple L ev pd,latticeVOAGen_selfDual L ev pd,
    latticeVOAGen_c2Cofinite L ev pd⟩

theorem start_strongFinite (m : ℕ) : StronglyFinite (start m) :=
  lattice_strongFinite _ _ _

theorem leech_strongFinite : StronglyFinite leechVOA := lattice_strongFinite _ _ _

theorem moon_selfDual : VnatVOA.SelfDual := by
  apply (VertexOperatorAlgebra.selfDual_iff VnatVOA_isSimple).mpr
  intro v hv
  rw [VnatVOA_grading_one,Submodule.mem_bot] at hv
  rw [hv,map_zero]

/-- These are the module-theoretic facts still required for membership.
No membership for a hypothetical competitor is assumed. It must satisfy
Good by the definition of the graph. -/
structure ModuleInputs : Prop where
  startRat : AdmissiblyRational (start 3)
  startHol : Holomorphic (start 3)
  leechRat : AdmissiblyRational leechVOA
  leechHol : Holomorphic leechVOA
  moonC2 : C2Cofinite VnatVOA
  moonRat : AdmissiblyRational VnatVOA
  moonHol : Holomorphic VnatVOA

theorem ModuleInputs.initial (h : ModuleInputs) : Good (pack (start 3)) :=
  ⟨(start_strongFinite 3).vacuum_ne_zero,⟨start_strongFinite 3,h.startRat⟩,h.startHol⟩

theorem ModuleInputs.lattice (h : ModuleInputs) : Good (pack leechVOA) :=
  ⟨leech_strongFinite.vacuum_ne_zero,⟨leech_strongFinite,h.leechRat⟩,h.leechHol⟩

theorem ModuleInputs.moon (h : ModuleInputs) : Good (pack VnatVOA) :=
  ⟨VnatVOA_vacuum_ne_zero,⟨⟨VnatVOA_isSimple,moon_selfDual,h.moonC2⟩,h.moonRat⟩,h.moonHol⟩

theorem ModuleInputs.inversion (h : ModuleInputs) : Edge leechPoint 2 moonPoint :=
  inversion_edge h.lattice h.moon

theorem not_quiet_start : ¬ Quiet (startAt 3) :=
  fun q => lattice_current _ _ _ (by rw [e8_power_rank]; decide)
    (show (start 3).grading 1 = ⊥ from quiet_iff.mp q)

theorem quiet_moon : Quiet moonPoint := quiet_iff.mpr VnatVOA_grading_one

theorem not_quiet_leech : ¬ Quiet leechPoint := fun q => leech_nonzero (quiet_iff.mp q)

theorem no_quiet_neighbor {n y} (s : Edge (startAt 3) n y) : ¬ Quiet y := by
  obtain ⟨Y,rfl⟩ := representative y
  obtain ⟨g,ord,⟨e⟩⟩ := s.both.1
  have pos : 0 < orderOf g := ord.symm ▸ (lt_of_lt_of_le (by decide : 0 < 2) s.order)
  exact fun q => no_direct_quiet pos e (quiet_iff.mp q)

theorem two_needed {ns y} (p : Path (startAt 3) ns y) (q : Quiet y) : 2 ≤ ns.length := by
  cases p with
  | nil => exact (not_quiet_start q).elim
  | cons s rest =>
    cases rest with
    | nil => exact (no_quiet_neighbor s q).elim
    | cons => simp

theorem bounds_to_moon {m ns} (p : Path (startAt m) ns moonPoint) :
    m = 3 ∧ 2 ≤ ns.length := by
  have e : VnatVOA.centralCharge = (start m).centralCharge :=
    p.charge _ _ rfl rfl VnatVOA_vacuum_ne_zero
  rw [moon_charge,charge_start] at e
  have t : 24 = 8*m := by exact_mod_cast e
  have hm : m = 3 := by omega
  subst m
  exact ⟨rfl,two_needed p quiet_moon⟩

#print axioms lattice_strongFinite
#print axioms moon_selfDual
#print axioms ModuleInputs.inversion
#print axioms bounds_to_moon
end MonsterRoute.Canonical
