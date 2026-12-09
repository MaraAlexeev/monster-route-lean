import GoalFromSeries
import GoalFromOrdinary
import MirrorFromHuang

/-! The same ordinary comparison theorems work for both purposes.
The rank-one lattice enters only in the construction of the coset. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster VOA.Huang.TensorCat VOA.Classification.COne
open MonsterRoute.Reflection.Single MonsterRoute.Reflection.Single.Series
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 22000
set_option backward.isDefEq.respectTransparency false

def NativeInputs : Prop :=
  ∀ U : Obj, StronglyRational U.V → ∃ F : FusionChoice U.V, Nonempty (Native.Data F)

theorem series_of_native (h : NativeInputs) : SeriesInputs := by
  intro n _ U L su src grid dim r
  obtain ⟨X,_,⟨a⟩⟩ := src
  obtain ⟨_,⟨b⟩⟩ := h U su
  obtain ⟨_,⟨l⟩⟩ := h (pack (rankOne n)) (V2m_stronglyRational n (NeZero.pos n))
  obtain ⟨D,P,p⟩ := Native.ordinary_base a su b grid dim
  obtain ⟨_,_,q⟩ := Native.ordinary_lattice (n := n) l
  exact ⟨⟨D,P,p⟩,Native.coherent p q su grid r⟩

theorem goal_of_native {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (reg : RegularInputs) (ordinary : OrdinaryTheory) (native : NativeInputs)
    (eigen : VOA.Huang.VerlindeEigen.FusionEigenInput.{0,0}) : Goal G := by
  have h : FusionInputs := fun U J _ _ _ => Fusion.rows_of_eigen eigen U.V J
  exact goal_of_ordinary iso reg ordinary (comparisons_of_series (series_of_native native) h) h

#print axioms series_of_native
#print axioms goal_of_native
end MonsterRoute.Canonical.Subdivision
end
