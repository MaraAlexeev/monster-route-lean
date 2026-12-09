import ActualTests
import VOA.Modularity.LowestWeightExistence
import HolomorphicInversion
import VOA.Classification.COne.Statement
import VOA.Modularity.FamilyIndexing

/-! Pin Zhu's representation to the modules in the split array.
Verify the niceness and vacuum conditions for the fusion theorem. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA VOA.VHat VOA.VHat.DLM3 Canonical Three MonsterRoute.Torsion
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {I : Type} {L : I → LWModule U}

structure ArrayData (L : I → LWModule U) : Prop where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U M (L x)
  faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j

theorem ArrayData.complete (a : ArrayData L) : VOA.Complete (family a.simple) := by
  intro M
  obtain ⟨h,c⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible M.isMod M.irreducible
  let N : LWModule U := {
    carrier := M.carrier
    isMod := M.isMod
    h := h
    realized := c.1
    isLow := c.2 }
  exact a.full N M.irreducible

/-- Positivity off the vacuum, independent of any residue convention. -/
def Positive [Zero I] (L : I → LWModule U) : Prop :=
  ∀ i w, (L i).isMod.weight w ≠ ⊥ → w.re ≤ 0 → i = 0

theorem ArrayData.vacuum [Zero I] (a : ArrayData L) (sr : StronglyRational U) (s : Positive L) :
    Nonempty (ModuleEquiv U (L 0).isMod (adjointModule U)) := by
  obtain ⟨i,⟨e⟩⟩ := a.complete (adj U sr)
  have v := (hasConformalWeight_adjoint U sr.toStronglyFinite.vacuum_ne_zero).1
  obtain rfl := s i 0 (e.weight_ne_bot v) (by simp)
  exact ⟨e.symm⟩

theorem ArrayData.nice [Zero I] (a : ArrayData L) (sr : StronglyRational U) (s : Positive L) :
    VOA.Classification.COne.Nice U := by
  refine ⟨sr,?_⟩
  intro M _ _ N ir empty w live
  let R : IrrModule U := { carrier := M, isMod := N, irreducible := ir }
  obtain ⟨i,⟨e⟩⟩ := a.complete R
  by_contra! le
  obtain rfl := s i w (e.weight_ne_bot live) le
  exact empty.false (e.trans (a.vacuum sr s).some)

theorem ArrayData.pinned [Fintype I] [DecidableEq I] (a : ArrayData L) (sr : StronglyRational U) :
    ∃ D : ModularData U I, D.Mfam = family a.simple ∧
      D.h = (fun x => (L x).h) ∧ ZhuModularityAnalytic D := by
  have irr : Irredundant (family a.simple) := a.faithful
  let t := equivΦ_of_irredundant_complete _ irr a.complete
  have : Finite (Φ U) := Finite.of_surjective t t.surjective
  refine zhuModularity_pinned_of_C2Cofinite_voaPBW _ _ sr.c2Cofinite
    (VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational
      (voaPBWBottomProjection (parabolicRepOfAMod U (regularAMod U))) sr.rational)
    (card_eq_card_Φ _ irr a.complete) (lowest a.simple) ?_
  intro i j ne _
  constructor
  intro e
  let P : IrrLWModule U := ⟨L i,a.simple i⟩
  let Q : IrrLWModule U := ⟨L j,a.simple j⟩
  have h : forwardMapIrr U (Quotient.mk (IrrLWModule.setoid U) P) =
      forwardMapIrr U (Quotient.mk (IrrLWModule.setoid U) Q) := by
    rw [forwardMapIrr_mk,forwardMapIrr_mk]
    exact Quotient.sound ⟨e⟩
  exact ne (a.faithful i j (Quotient.exact ((zhuBijective_of_voaPBW U).1 h)))

structure Pinned [Fintype I] [DecidableEq I] (a : ArrayData L) (D : ModularData U I) : Prop where
  fam : D.Mfam = family a.simple
  low : D.h = fun x => (L x).h
  law : ZhuModularityAnalytic D

#print axioms ArrayData.complete
#print axioms ArrayData.vacuum
#print axioms ArrayData.nice
#print axioms ArrayData.pinned
end MonsterRoute.Fusion
