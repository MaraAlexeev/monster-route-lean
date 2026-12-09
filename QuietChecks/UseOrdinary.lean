import GoalFromNative
import HuangCorrespondence
import VOA.Huang.HexagonCloseResidual

/-! Use one choice of associator
and braiding for induction and both comparisons. This combines the
subdivision and reflection projects' proposed Huang applications. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Huang VOA.Huang.TensorCat VOA.Moonshine AutMonster
open MonsterRoute.Reflection.Single.Series
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 26000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

def nativeData (F : FusionChoice V) (s : StronglyRational V) : Native.Data F where
  c := {
    B := evalAssoc F (ordinaryFourPointInput_pbw F s)
    evaluates := evalAssoc_fourPoint F (ordinaryFourPointInput_pbw F s)
    nat := (naturalReassociationOfEvaluation F (ordinaryFourPointInput_pbw F s)).associator_naturality
    pent := pentagonOnModes_of_fivePointSewing F _ (fivePointSewingInput_stronglyRational_pbw F s)
    tri := triangleOnModes_pbw F s }
  braided := HexagonClose.braidedCategory_stronglyRational_pbw F s
  upper := HexagonClose.braidedCategory_stronglyRational_pbw_braiding F s

theorem ordinary_and_native : OrdinaryTheory ∧ NativeInputs := by
  constructor
  · intro U s
    let F := fusionChoice_pbw s
    let d := nativeData F s
    exact OppositeTensor.Ordinary.Huang.of_native F d.c.B d.c.nat d.c.pent d.c.tri
      d.braided d.upper s d.c.additive d.c.linear d.c.evaluates
      (fun X Y Z T => (ordinaryFourPointFaithfulness_pbw F s X Y Z T).1)
      (HexagonClose.iterate_eq_product_of_small F s)
  intro U s
  exact ⟨fusionChoice_pbw s,⟨nativeData _ s⟩⟩

theorem goal_of_regular_eigen {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) (eigen : VOA.Huang.VerlindeEigen.FusionEigenInput.{0,0}) : Goal G :=
  goal_of_native iso reg ordinary_and_native.1 ordinary_and_native.2 eigen

#print axioms ordinary_and_native
#print axioms goal_of_regular_eigen
end MonsterRoute.Canonical.Subdivision
end
