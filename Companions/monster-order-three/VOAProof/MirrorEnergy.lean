import MirrorGrades
import MirrorAnalytic

/-! Apply tensor grading to the actual unnormalized coset action.
The ordinary module finiteness, lower bound and complete grading
require no hypotheses beyond the two factor actions. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single
open VOA Module Canonical.Subdivision TensorProduct Gluing
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {A M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] {L : Label n → LWModule U.V}

theorem restricted_energy (t : ℤ) (B : Packet (family (U := U) L t) M)
    (T : A →ₗ[ℂ] ℤ → End ℂ M) (f : U.A →ₗ[ℂ] A) (g : Lattice.Lat n →ₗ[ℂ] A)
    (r : Restriction (U := U) L t B (fun u => T (f u)) (fun b => T (g b)))
    {ω} (e : ω = f U.V.conformalVector + g (rankOne n).conformalVector) :
    Grades.Acts (U := U) (block (U := U) L t) (fun i => t+2*i.val) B (T ω 1) := by
  intro i α β u v a b
  have x := (block (U := U) L t i).isMod.L0_weight α u a
  have y := (Grades.lat (fun j : ZMod n => t+2*j.val) i).L0_weight β v b
  rw [e,map_add,Pi.add_apply,LinearMap.add_apply,
    ← r.left i U.V.conformalVector 1 u v,r.right i (rankOne n).conformalVector 1 u v]
  change B.inc i (_ ⊗ₜ[ℂ] v) + B.inc i (u ⊗ₜ[ℂ] _) = _
  change mode ((block (U := U) L t i).isMod.YM U.V.conformalVector) 1 u = _ at x
  change mode ((Grades.lat (fun j : ZMod n => t+2*j.val) i).YM (rankOne n).conformalVector) 1 v = _ at y
  rw [x]
  unfold Grades.lat at y
  rw [y,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,map_smul,map_smul,add_smul]

namespace Analytic.Line
variable {D : Line n A} {C : Conformal D.fields}

def Action.graded (R : D.Action C M) (B : Packet (family (U := U) L 1) M)
    (f : U.A →ₗ[ℂ] A) (g : Lattice.Lat n →ₗ[ℂ] A)
    (r : Restriction (U := U) L 1 B (fun u => R.Y (f u)) (fun b => R.Y (g b)))
    (e : C.ω = f U.V.conformalVector + g (rankOne n).conformalVector) : D.Coset C M where
  toAction := R
  weight := (R.Y C.ω 1).eigenspace
  internal := Grades.internal _ _ _ _ (restricted_energy 1 B R.Y f g r e)
  finite := Grades.finite _ _ _ _ (restricted_energy 1 B R.Y f g r e)
  lower := Grades.lower _ _ _ _ (restricted_energy 1 B R.Y f g r e)
  energy := fun _ _ h => End.mem_eigenspace_iff.mp h

#print axioms Action.graded
end Analytic.Line
end MonsterRoute.Reflection.Single
end
