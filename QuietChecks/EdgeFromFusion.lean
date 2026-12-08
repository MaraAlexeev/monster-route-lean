import QuietMirror
import FusionApplication

/-! With split fusion on the common fixed algebra, the only
additional extension here is the rank-one mirror construction. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Three MonsterRoute.Torsion Reflection.Single
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {U X Y E : Obj}
  {L : Label p → LWModule U.V}

theorem edge_from_fusion {M : Type} [AddCommGroup M] [Module ℂ M] {T : OrdVModule E.V M}
    (input : Fusion.HuangAt U.V (Label p))
    (sr : StronglyRational U.V) (charge : U.V.centralCharge = 24)
    (s : Spectrum L) (grid : SplitFusion (U := U) L)
    (A : Copy U X L (H p p)) (B : Copy U Y L (H p 1))
    (hx : Good X) (hy : Good Y) (qx : X.quiet) (qy : Y.quiet)
    (aux : Reflection.Single.Extension (U := U) L E T) :
    Mirror U L ∧ point X = point Y := by
  let data : Fusion.ArrayData L := ⟨grid.simple,grid.full,grid.faithful⟩
  have inv := Fusion.normalized input data sr s charge grid.fusion
    (source_realized (A.asSum horizIndex) hx.2.1 hx.2.2 sr.c2Cofinite s grid.simple)
    (target_realized B hy sr.c2Cofinite s grid.simple)
  exact quiet_edge_of_law sr charge s grid A B hx hy qx qy (fun _ => inv) aux

#print axioms edge_from_fusion
end MonsterRoute.Canonical.Subdivision
