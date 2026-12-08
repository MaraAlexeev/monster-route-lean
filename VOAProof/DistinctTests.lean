import PrimaryTrace
import VOA.Modularity.StronglyRationalFamily

/-! Trace independence for the very modules on the grid. Faithfulness
on simple labels transfers to their tops by the PBW Zhu bijection. -/
noncomputable section
namespace MonsterRoute.Three
open VOA VOA.VHat VOA.VHat.DLM3
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {D : Type} {L : D → LWModule U}

def family (simple : ∀ i, (L i).isMod.IsIrreducible) (i : D) : IrrModule U where
  carrier := (L i).carrier
  isMod := (L i).isMod
  irreducible := simple i

theorem lowest (simple : ∀ i, (L i).isMod.IsIrreducible) (i : D) :
    HasConformalWeight (family simple i).isMod (L i).h :=
  ⟨(L i).realized,(L i).isLow⟩

theorem distinguish [Fintype D] [DecidableEq D] (sr : StronglyRational U)
    (simple : ∀ i, (L i).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j) :
    TraceIndependent (family simple) (fun i => (L i).h) := by
  have pr := voaPBWBottomProjection (parabolicRepOfAMod U (regularAMod U))
  have ss := VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational pr sr.rational
  refine traceIndependent_of_bottomSeparation _ _ (lowest simple)
    (fun i => onePointSubexp_of_c2 U _ (lowest simple i) (vacuumGradeZero_holds U) sr.c2Cofinite)
    (isSimpleAMod_lowestAMod_of_semisimple _ _ pr ss (lowest simple)) ?_
  intro i j ne _
  constructor
  intro e
  let P : IrrLWModule U := ⟨L i,simple i⟩
  let Q : IrrLWModule U := ⟨L j,simple j⟩
  have h : forwardMapIrr U (Quotient.mk (IrrLWModule.setoid U) P) =
      forwardMapIrr U (Quotient.mk (IrrLWModule.setoid U) Q) := by
    rw [forwardMapIrr_mk,forwardMapIrr_mk]
    exact Quotient.sound ⟨e⟩
  exact ne (faithful i j (Quotient.exact ((zhuBijective_of_voaPBW U).1 h)))

#print axioms distinguish
end MonsterRoute.Three
