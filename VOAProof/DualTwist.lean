import OppositeGrading
import OppositeJacobi

/-! The restricted dual of a twist is a twist for the inverse
automorphism. No simplicity, rationality or semisimplicity is needed. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

open Fractional
variable {g : Aut V} {n : ℕ} (T : TwistedModule g n M)

variable [NeZero n] (per : g^n = 1) (wt : R.weight = T.weight)

include per wt in
theorem supported (j : ℕ) (u : A) (hu : u ∈ (g⁻¹).twistedEigenspace n j)
    (k : ℤ) (bad : (k+j)%n ≠ 0) : field R T u k = 0 := by
  refine by_phase (by rw [inv_pow,per,inv_one]) hu (fun y => field R T y k = 0) ?_ ?_
  · intro p y dy by'
    obtain ⟨d,eq,h⟩ := opposite_phase by'
    apply LinearMap.ext
    intro f
    apply separates R
    intro x
    rw [adjoint R T per wt _ _ dy _ (p.toNat+1) (by omega),sum_eq_zero,mul_zero]
    · simp
    intro a _
    rw [T.support d _ (h a) _ (mt (residue eq p k a).mp bad)]
    simp
  intro a b h t
  rw [map_add,Pi.add_apply,h,t,add_zero]

def dualTwist (period : g^n = 1) (weights : R.weight = T.weight) : TwistedModule g⁻¹ n (RestrictedDual R) where
  YM := field R T
  vacuum_YM := vacuum R T period weights
  truncation := truncation R T
  support := supported R T period weights
  jacobi := transfer T period (adjoint R T period weights) (truncation R T) (separates R)
  weight := RestrictedDual.weight R
  isInternal := (contragredientModule R).isInternal
  L0_weight := energy R T period weights
  finrank := (contragredientModule R).finrank
  boundedBelow := (contragredientModule R).boundedBelow

#print axioms dualTwist
end MonsterRoute.Opposite
end
