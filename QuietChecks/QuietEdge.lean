import QuietMirror
import TensorCube

/-! A prime quiet edge is a loop under the two specified auxiliary
extension hypotheses. Both copies and both auxiliary constructions
refer to exactly the same lowest-weight modules. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Three MonsterRoute.Torsion Reflection.Single
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {U X Y E : Obj}
  {L : Label p → LWModule U.V}

theorem quiet_edge {M : Type} [AddCommGroup M] [Module ℂ M] {T : OrdVModule E.V M}
    (sr : StronglyRational U.V) (charge : U.V.centralCharge = 24)
    (s : Spectrum L) (grid : SplitFusion (U := U) L)
    (A : Copy U X L (H p p)) (B : Copy U Y L (H p 1))
    (hx : Good X) (hy : Good Y) (qx : X.quiet) (qy : Y.quiet)
    (cube : TensorCube s) (aux : Reflection.Single.Extension (U := U) L E T) :
    Mirror U L ∧ point X = point Y :=
  quiet_edge_of_traces sr charge s grid A B hx hy qx qy
    (cube_traces (A.asSum horizIndex) hx.2.1 hx.2.2 sr.c2Cofinite s grid.simple
      (cube.grades charge)) aux

#print axioms quiet_edge
end MonsterRoute.Canonical.Subdivision
