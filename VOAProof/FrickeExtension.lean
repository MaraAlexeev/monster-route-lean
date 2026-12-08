import ChargedEnergy
import ChargedCopies
import IsotropicLabels

/-! A sufficient input phrased in terms of an extension and its
individual summands. The extension itself remains to be constructed.
The charged ground vector is supplied by the given twist, and its
weight for the ambient stress tensor is a conclusion. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

open Fractional
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {g : Aut V} {h k : W.grading 1} {s : Sample g (orderOf g)}

structure ExtensionData (h k : W.grading 1) (s : Sample g (orderOf g)) where
  axes : Axes h k
  core : Core h k (fixedTheory g)
  stress : ∃ b : ℂ, core.put (fixedTheory g).conformalVector = W.conformalVector -
    (1/(4*(orderOf g:ℂ))) • W.smul h (-1) h - b • W.smul k (-1) k
  a : ℂ
  primitive : IsPrimitiveRoot a (orderOf g)
  copies : Copies core s a
  ground : s.carrier →ₗ[ℂ] A
  nonzero : ground s.x ≠ 0
  charge : HighestAt h k 2 0 (ground s.x)
  energy : ground (s.twist.YM V.conformalVector (orderOf g) s.x) =
    W.smul (core.put (fixedTheory g).conformalVector) 1 (ground s.x)

theorem ExtensionData.auxiliary (T : ExtensionData h k s) (q : V.grading 1 = ⊥)
    (pos : 0 < orderOf g) (fricke : s.w = 1-1/(orderOf g:ℂ))
    {Y : Obj} (use : usesFirst s.twist Y) : Auxiliary s := by
  obtain ⟨b,stress⟩ := T.stress
  have low := T.energy.symm
  rw [s.twist.L0_weight _ _ s.mem,map_smul,fricke] at low
  obtain ⟨e,_,ne,he,ke⟩ := T.core.fricke_current pos stress T.nonzero T.charge low
  exact T.copies.auxiliary T.primitive q T.axes e ne he ke use

/-- With the Fricke weight and the indicated summands, any realized
extension returns to the original theory, up to conformal isomorphism. -/
theorem ExtensionData.destination (T : ExtensionData h k s) (q : V.grading 1 = ⊥)
    (pos : 0 < orderOf g) (fricke : s.w = 1-1/(orderOf g:ℂ))
    {Y : Obj} (use : usesFirst s.twist Y) (hy : StronglyRational Y.V)
    (hv : StronglyRational V) : ∃ j : Inclusion Y.V V, Function.Bijective j.f := by
  have p := fits_of_auxiliary (T.auxiliary q pos fricke use)
  obtain ⟨_,_,⟨D⟩⟩ := use
  exact D.identify hy hv p

#print axioms ExtensionData.auxiliary
#print axioms ExtensionData.destination
#check ExtensionData.destination
end MonsterRoute.Reflection
