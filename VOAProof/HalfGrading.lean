import HalfFields
import HalfQuotient

/-! Assemble the normalized half-integer Jacobi identity, grading
and vacuum into a twisted module. The column may still be reducible. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup G] [Fintype G] {V : VertexOperatorAlgebra A} {g : Aut V}

structure Grading (D : Fields G g M) where
  unit : D.P.In 0 V.vacuum
  omega : D.P.In 0 V.conformalVector
  vacuum : ∀ k, D.Y V.vacuum k = if k = -2 then 1 else 0
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  grid : ∀ a, weight a ≠ ⊥ → ∃ k : ℕ, a = (k:ℂ)/2
  energy : ∀ a x, x ∈ weight a → D.Y V.conformalVector 2 x = a • x

variable {D : Fields G g M}

def Grading.twist (R : Grading D) : TwistedModule g 2 M where
  YM := D.norm
  vacuum_YM := fun k => by rw [D.neutral R.unit,R.vacuum]; norm_num
  truncation := D.truncates
  support := fun j u hu k h => D.supported j u hu k (by simpa only [Nat.cast_ofNat] using h)
  jacobi := by
    intro j u hu v x l k m hk
    norm_num only [Nat.cast_ofNat] at hk
    simpa only [identity,left,right,Nat.cast_ofNat] using D.norm_identity j u hu v x l k m hk
  weight := R.weight
  isInternal := R.internal
  L0_weight := fun a x m => by
    rw [D.neutral R.omega]
    exact R.energy a x m
  finrank := R.finite
  boundedBelow := by
    refine ⟨0,fun a h => ?_⟩
    obtain ⟨k,rfl⟩ := R.grid a h
    rw [show (k:ℂ)/2 = (((k:ℝ)/2):ℝ) by push_cast; rfl,Complex.ofReal_re]
    positivity

theorem Grading.unchanged (R : Grading D) {u} (hu : D.P.In 0 u) (k) :
    R.twist.YM u k = D.Y u k := D.neutral hu k

#print axioms Grading.twist
end MonsterRoute.Fractional.Column
