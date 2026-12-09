import MirrorSimple
import MirrorTensor

/-! Build both objects at once from the restrictions of an abelian
intertwining algebra to the line and to a single orthogonal coset. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Integral
open VOA Module Canonical.Subdivision
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {A M : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {D : Gluing.Fields (ZMod n) A} {C : Gluing.Conformal D}

structure Data (L : Label n → LWModule U.V) (R : CosetFields C M) where
  iso : ∀ i, D.P.O i i = 0
  returns : Returns D
  base : U.A →ₗ[ℂ] A
  lat : Lattice.Lat n →ₗ[ℂ] A
  base_zero : ∀ u, D.proj 0 (base u) = base u
  lat_zero : ∀ b, D.proj 0 (lat b) = lat b
  stress : C.ω = base U.V.conformalVector + lat (rankOne n).conformalVector
  states : Packet (family (U := U) L 0) A
  modules : Packet (family (U := U) L 1) M
  sector : ∀ i x, D.proj i x = states.inc i (states.proj i x)
  even : Restriction (U := U) L 0 states
    (fun u => mode (D.Y (base u))) (fun b => mode (D.Y (lat b)))
  odd : Restriction (U := U) L 1 modules
    (fun u => R.Y (base u)) (fun b => R.Y (lat b))
  unit : U.A ≃ₗ[ℂ] parts L 0 0
  adjoint : ∀ u k v, unit (U.V.smul u k v) =
    mode ((L (label n 0 0)).isMod.YM u) k (unit v)

namespace Data
variable {L : Label n → LWModule U.V} {R : CosetFields C M}
    (B : Data (U := U) L R)

def tensor (ir : IrreduciblePieces D) (S : D.P.Solution) :
    TensorData (U := U) L (pack (C.build S)) (R.ordinary S) where
  simple := simple C S ir B.returns
  base := B.base
  lat := B.lat
  stress := B.stress
  states := B.states
  modules := B.modules
  even := by
    change Restriction (U := U) L 0 B.states
      (fun u => mode (D.corrected S (B.base u))) (fun b => mode (D.corrected S (B.lat b)))
    simp only [D.neutral S _ (B.base_zero _),D.neutral S _ (B.lat_zero _)]
    exact B.even
  odd := by
    change Restriction (U := U) L 1 B.modules
      (fun u k => mode (R.fields S (B.base u)) k) (fun b k => mode (R.fields S (B.lat b)) k)
    simp only [R.mode_fields,R.neutral S (B.base_zero _),R.neutral S (B.lat_zero _)]
    exact B.odd
  unit := B.unit
  adjoint := B.adjoint

include B in
theorem one_coset (su : StronglyRational U.V) (ir : IrreduciblePieces D) :
    OneCoset (U := U) L := by
  obtain ⟨S⟩ := D.P.normalize (Gluing.cyclePeriods (NeZero.pos n)) B.iso
  exact (B.tensor ir S).one_coset su

include B in
theorem mirror (su : StronglyRational U.V) (ir : IrreduciblePieces D)
    (grid : SplitFusion (U := U) L) (quiet : U.quiet)
    (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid (B.one_coset su ir) quiet weight

end Data
#print axioms Data.mirror
end MonsterRoute.Reflection.Single.Integral
end
