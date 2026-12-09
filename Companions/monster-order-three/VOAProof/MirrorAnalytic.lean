import MirrorExchange
import MirrorDiagonal
import MirrorPhases
import MirrorRaw

/-! Analytic input option for the single-coset proof. Take uncorrected
integral fields on the two chosen lists. The two factor cocycles and
their usual traces determine every scalar used here. On both lists
the only three-field comparisons required are analytic ones, tested
against separating families, with the two product orders compared
to the iterate on their respective overlaps. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Analytic
open VOA Module Canonical.Subdivision Gluing Crossing
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {A M : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M]

structure Line (n : ℕ) [NeZero n] (A : Type) [AddCommGroup A] [Module ℂ A] where
  P : Cocycle (ZMod n × ZMod n) Phase
  Q : Cocycle (ZMod (2*n)) Phase
  trace : ∃ c, Phases.Trace P Q c
  blocks : Fractional.Column.Blocks (ZMod n) A
  Y : A →ₗ[ℂ] FormalDist (End ℂ A)
  cut : Channels.Truncated (modes Y)
  shifts : ∀ i j x y, blocks.In i x → blocks.In j y → ∀ m, blocks.In (i+j) (Y x m y)
  compare : ∀ i j k u v x, blocks.In i u → blocks.In j v → blocks.In k x →
    let T := Phases.restrict (Phases.tensor P Q)
    Duality (modes Y) (modes Y) u v x
      (scalar (-T.F i j k)) (scalar (-T.O i j - T.F j i k))

namespace Line
variable (D : Line n A)

def fields : Fields (ZMod n) A where
  P := Phases.restrict (Phases.tensor D.P D.Q)
  proj := D.blocks.p
  total := D.blocks.total
  idem := D.blocks.same
  off := D.blocks.other
  Y := D.Y
  shifts := D.shifts
  braided := fun i j u v hu hv => Crossing.braided D.Y _ D.blocks.p D.cut
    (fun k x hx => D.compare i j k u v x hu hv hx)

theorem isotropic (i) : D.fields.P.O i i = 0 := by
  obtain ⟨_,h⟩ := D.trace
  exact Phases.isotropic h i

/-- One choice of opposite states in each tensor summand suffices.
The two lower-truncated factor series only need to be nonzero.
The integer shift d allows for the chosen fractional representatives. -/
theorem returns
    {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (j : TensorProduct ℂ P Q →ₗ[ℂ] A) (inj : Function.Injective j)
    (h : ∀ i, ∃ u v, D.blocks.In (-i) u ∧ D.blocks.In i v ∧
      ∃ (r : ℤ → P) (s : ℤ → Q) (d : ℤ),
      (∃ a, ∀ k, k < a → r k = 0) ∧ (∃ b, ∀ k, k < b → s k = 0) ∧
      (∃ k, r k ≠ 0) ∧ (∃ k, s k ≠ 0) ∧
      ∀ k, mode (D.Y u) (-1-d-k) v = j (tensorCoeff r s k)) :
    Integral.Returns D.fields := by
  intro i
  obtain ⟨u,v,hu,hv,r,s,d,l,m,x,y,a⟩ := h i
  obtain ⟨k,nz⟩ := tensor_live r s l m x y
  refine ⟨u,v,-1-d-k,hu,hv,?_⟩
  change mode (D.Y u) _ v ≠ 0
  rw [a]
  exact fun e => nz (inj (e.trans (map_zero j).symm))

structure Action (C : Conformal D.fields) (M : Type) [AddCommGroup M] [Module ℂ M] where
  blocks : Fractional.Column.Blocks (ZMod n) M
  Y : A →ₗ[ℂ] ℤ → End ℂ M
  cut : Channels.Truncated Y
  shifts : ∀ {i j u x}, D.blocks.In i u → blocks.In j x → ∀ k, blocks.In (i+j) (Y u k x)
  compare : ∀ i j k u v x, D.blocks.In i u → D.blocks.In j v → blocks.In k x →
    let T := Phases.column (Phases.tensor D.P D.Q)
    Duality (modes D.Y) Y u v x
      (scalar (-T.F i j k)) (scalar (-D.fields.P.O i j - T.F j i k))
  vacuum : ∀ k, Y C.vac k = if k = -1 then 1 else 0

structure Coset (C : Conformal D.fields) (M : Type) [AddCommGroup M] [Module ℂ M]
    extends D.Action C M where
  weight : ℂ → Submodule ℂ M
  internal : DirectSum.IsInternal weight
  finite : ∀ a, FiniteDimensional ℂ (weight a)
  lower : ∃ b : ℝ, ∀ a, weight a ≠ ⊥ → b ≤ a.re
  energy : ∀ a x, x ∈ weight a → Y C.ω 1 x = a • x

variable {C : Conformal D.fields}

def raw (R : D.Coset C M) : Integral.CosetFields C M where
  E := Phases.column (Phases.tensor D.P D.Q)
  Q := R.blocks
  Y := R.Y
  cut := R.cut
  acts := R.shifts
  jac := by
    intro i j k u v x hu hv hx
    obtain ⟨S⟩ := D.fields.P.normalize (cyclePeriods (NeZero.pos n)) D.isotropic
    exact mixed C S _ R.Y R.cut hu hv k x (R.compare i j k u v x hu hv hx)
  vacuum := R.vacuum
  weight := R.weight
  internal := R.internal
  finite := R.finite
  lower := R.lower
  energy := R.energy

/-- Supply the `iso` field of B by D.isotropic and its adjoint
identification by origin applied to the existing source realization. -/
theorem mirror {U : Obj} {L : Label n → LWModule U.V} (R : D.Coset C M)
    (B : Integral.Data (U := U) L (D.raw R)) (su : StronglyRational U.V)
    (grid : SplitFusion (U := U) L) (quiet : U.quiet)
    (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  B.raw_mirror su grid quiet weight

#print axioms returns
#print axioms mirror
end Line
end MonsterRoute.Reflection.Single.Analytic
end
