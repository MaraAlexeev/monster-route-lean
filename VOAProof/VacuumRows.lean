import RowPinned
import VOA.Huang.VerlindeVacuumFusion

/-! The two vacuum applications on the very same pinned family. Only
simultaneous diagonalization remains an upstream premise here. -/
namespace MonsterRoute.Fusion
open VOA VOA.Huang.VerlindeVacuum

theorem rows_of_eigen (eigen : VOA.Huang.VerlindeEigen.FusionEigenInput.{0,0})
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : VertexOperatorAlgebra A) (J : Type) [Fintype J] [DecidableEq J] [Zero J] :
    RowHuang U J := by
  classical
  intro D nice law irr full vac
  obtain ⟨σ,h⟩ := vacuumFusionInput A U nice _ D law irr full 0 vac
  refine ⟨VOA.Huang.VerlindeEigen.famFusion_vac_right D irr 0 vac,⟨σ,h,?_⟩,
    eigen A U nice _ D law irr full 0 vac⟩
  intro i
  have b := famFusion_vacuum_le D nice 0 vac i (σ i)
  rw [h,ite_eq_left rfl] at b
  split at b
  · rename_i e
    obtain ⟨f⟩ := e
    exact f.symm.weight_ne_bot (contragredient_weight_ne_bot _ (D.hasWeight i).1)
  · omega

#print axioms rows_of_eigen
end MonsterRoute.Fusion
