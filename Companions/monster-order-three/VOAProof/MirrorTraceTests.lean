import MirrorLatticeSign

/-! A sign check for subdivision when both ordinary axes have been
realized. These few extra exchange tests replace the trace hypothesis.
They concern arrows outside the two lists in general, so no inference
from the earlier restricted tests alone is intended. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Canonical.Subdivision Gluing
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}
    {P : Cocycle (Label n) Phase} {Q : Cocycle (ZMod (2*n)) Phase}

structure Primitive (L : Label n → LWModule U.V) (P : Cocycle (Label n) Phase)
    (Q : Cocycle (ZMod (2*n)) Phase) : Prop where
  axis : ∀ i ∈ ({(1,0),(0,1)} : Set (Label n)),
    ∃ J : Op (L i) (L i) (L (i+i)), J ≠ 0 ∧ SwapTest (swapPhase P i i) J J
  cross : ∃ (I : Op (L (1,0)) (L (0,1)) (L (1,1))) (J : Op (L (0,1)) (L (1,0)) (L (1,1))),
    I ≠ 0 ∧ J ≠ 0 ∧ SwapTest (swapPhase P (1,0) (0,1)) I J ∧
      SwapTest (swapPhase P (0,1) (1,0)) J I
  root : ∃ J : Op (lattice n 1) (lattice n 1) (lattice n (1+1)),
    J ≠ 0 ∧ SwapTest (swapPhase Q 1 1) J J

theorem trace_of_axes (src : Canonical.Subdivision.Copy U X L (H n n))
    (dst : Canonical.Subdivision.Copy U Y L (H n 1))
    (sx : X.V.IsSimple) (sy : Y.V.IsSimple) (r : Residues (U := U) L)
    (dim : Dimensions (U := U) L) (h : Primitive (U := U) L P Q) :
    Phases.Trace P Q (-turn) := by
  obtain ⟨I,i,a⟩ := h.axis (1,0) (by simp)
  obtain ⟨J,j,b⟩ := h.axis (0,1) (by simp)
  obtain ⟨C,D,c,d,u,v⟩ := h.cross
  obtain ⟨E,e,w⟩ := h.root
  exact four_signs P Q turn
    (axis_sign dst sy dim (1,0) (by simp [mem_H]) I i a)
    (axis_sign src sx dim (0,1) (by simp [mem_H,Nat.div_self (NeZero.pos n)]) J j b)
    (cross_sign r dim C D c d u v) (lattice_sign E e w)

#print axioms trace_of_axes
end MonsterRoute.Reflection.Single.Series
end
