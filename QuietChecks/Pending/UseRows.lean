import RowPinned
import VOA.Huang.GenusOneG1fSeparation
import VOA.Huang.VerlindeVacuumFusion

/-! Pending the upstream genus-one import. The vacuum upper bound
identifies the same partner as in the numerical vacuum formula. -/
namespace MonsterRoute.Fusion
open VOA VOA.Huang.VerlindeVacuum

theorem rowHuang {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [Zero J] :
    RowHuang U J := by
  classical
  intro D nice law irr full vac
  obtain ⟨σ,h⟩ := vacuumFusionInput A U nice _ D law irr full 0 vac
  refine ⟨VOA.Huang.VerlindeEigen.famFusion_vac_right D irr 0 vac,⟨σ,h,?_⟩,
    VOA.Huang.GenusOneG1f.fusionEigenInput_holds A U nice _ D law irr full 0 vac⟩
  intro i
  have b := famFusion_vacuum_le D nice 0 vac i (σ i)
  rw [h,ite_eq_left rfl] at b
  split at b
  · next e =>
      obtain ⟨f⟩ := e
      exact f.symm.weight_ne_bot (contragredient_weight_ne_bot _ (D.hasWeight i).1)
  · omega

#print axioms rowHuang
end MonsterRoute.Fusion
