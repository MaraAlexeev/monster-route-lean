import GoalFromActions
import OrdinaryInduction
import VacuumRows

/-! There is no independent twisted input and no assumption of a
table, positivity, horizontal support, or an abstract label group
on the admissible branch. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster OppositeTensor.Ordinary
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def OrdinaryTheory : Prop :=
  ∀ U : Obj, StronglyRational U.V → HasCorrespondence U.V

theorem goal_of_ordinary {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) (ordinary : OrdinaryTheory)
    (comparisons : ComparisonInputs) (huang : FusionInputs) : Goal G := by
  refine goal_of_actions iso reg ?_ ?_ comparisons huang
  · intro X g n _ hx adm sr
    exact (OppositeTensor.Ordinary.from_ordinary hx adm.2.1 (ordinary (pack (fixedTheory g)) sr)).2
  intro X g n _ hx _ ord _ nice
  exact (OppositeTensor.Ordinary.from_ordinary hx ord (ordinary (pack (fixedTheory g)) nice.1)).1

theorem goal_of_eigen {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) (ordinary : OrdinaryTheory)
    (comparisons : ComparisonInputs) (eigen : VOA.Huang.VerlindeEigen.FusionEigenInput.{0,0}) :
    Goal G := by
  apply goal_of_ordinary iso reg ordinary comparisons
  intro U J _ _ _
  exact Fusion.rows_of_eigen eigen U.V J

#print axioms goal_of_ordinary
#print axioms goal_of_eigen
end MonsterRoute.Canonical.Subdivision
