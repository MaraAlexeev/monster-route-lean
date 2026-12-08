import ColumnFactor
import LineTurn
import HalfGrading

/-! Assemble a half-column from the original unnormalized fields.
The raw identity uses the product before line normalization. Both
orders of composition are rescaled by the same line coefficient. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N n : ℕ} [NeZero N] {D : Gluing.Fields (ZMod N) A} {C : Gluing.Conformal D}

structure Raw (C : Gluing.Conformal D) (M : Type) [AddCommGroup M] [Module ℂ M] where
  E : Extension D.P
  Q : Blocks (ZMod N) M
  Y : A →ₗ[ℂ] ℤ → End ℂ M
  cut : Trunc Y
  support : ∀ a u, D.proj a u = u → ∀ k : ℤ, (k+a.val)%2 ≠ 0 → Y u k = 0
  acts : ∀ {a c u x}, D.proj a u = u → Q.In c x → ∀ l, Q.In (a+c) (Y u l x)
  jac : ∀ {a b c u v x}, D.proj a u = u → D.proj b v = v → Q.In c x →
    ∀ l k m : ℤ, (k+a.val)%2 = 0 →
    (∑ᶠ i, E.rawLeft Y a b c u v x l k m i) =
      ∑ᶠ i : ℕ, cbinom ((k:ℂ)/2) i • Y (mode (D.Y u) (l+i) v) (k+m-i*2) x
  vacuum : ∀ k, Y C.vac k = if k = -2 then 1 else 0
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  grid : ∀ a, weight a ≠ ⊥ → ∃ k : ℕ, a = (k:ℂ)/2
  energy : ∀ a x, x ∈ weight a → Y C.ω 2 x = a • x

namespace Raw
variable (R : Raw C M) (S : D.P.Solution) {a : ℂ} (pr : IsPrimitiveRoot a N) (eq : N = 2*n)

include eq in
theorem parity_support (j : ℕ) (u) (hu : u ∈ (((normalizedLine C S).turn pr ^ n)).twistedEigenspace 2 j) (k : ℤ)
    (hk : (k+j)%2 ≠ 0) : R.Y u k = 0 := by
  refine (normalizedLine C S).toBlocks.total_of_add u (fun y => R.Y y k = 0) (fun _ _ h t => by
    rw [map_add,Pi.add_apply,h,t,add_zero]) (fun i => ?_)
  by_cases z : (normalizedLine C S).p i u = 0
  · rw [z,map_zero]; rfl
  have t := (normalizedLine C S).parity pr eq ((normalizedLine C S).same i u) z ((normalizedLine C S).aligned pr i n j u hu)
  exact R.support i _ ((normalizedLine C S).same i u) k (by omega)

def fields (eq : N = 2*n) : Fields (ZMod N) ((normalizedLine C S).turn pr ^ n) M where
  P := (normalizedLine C S).toBlocks
  Q := R.Q
  F := R.E.residual S
  Y := R.Y
  cut := R.cut
  aligned := fun i => (normalizedLine C S).aligned pr i n
  support := R.parity_support S pr eq
  products := (normalizedLine C S).product
  acts := R.acts
  jac := by
    intro b d c u w x hu hw hx j ph l k m hk
    by_cases z : u = 0
    · subst u
      simp [before,right,PreVertexAlgebra.smul_zero_left]
    have t := (normalizedLine C S).parity pr eq hu z ph
    have raw := R.jac hu hw hx l k m (by omega)
    refine Eq.trans ?_ ((congrArg (Gluing.scalar (S.c b d) • ·) raw).trans ?_)
    · rw [smul_finsum]
      exact finsum_congr (fun i => R.E.raw_eq S R.Y b d c u w x l k m i)
    · rw [smul_finsum]
      refine finsum_congr fun i => ?_
      have prod : (C.build S).smul u (l+i) w =
          Gluing.scalar (S.c b d) • mode (D.Y u) (l+i) w :=
        D.product S b d u w hu hw (-(l+i)-1)
      rw [right,prod,map_smul,Pi.smul_apply,LinearMap.smul_apply]
      exact smul_comm _ _ _

def grading (eq : N = 2*n) : Grading (R.fields S pr eq) where
  unit := C.vac_zero
  omega := C.stress_zero
  vacuum := R.vacuum
  weight := R.weight
  internal := R.internal
  finite := R.finite
  grid := R.grid
  energy := R.energy

#print axioms grading
end Raw
end MonsterRoute.Fractional.Column
