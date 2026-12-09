import MirrorChooseTables
import MirrorTraceTests

/-! The two comparisons with ordinary axes determine the sign. The
remaining input is coherence of the scalar values for compatible choices
of arrows. Independent choices on overlapping lists need not agree. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Canonical.Subdivision Gluing
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 14000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}

def Matches (D : Normalized (U := U) L) (P : Cocycle (Label n) Phase)
    (Q : Cocycle (ZMod (2*n)) Phase) : Prop :=
  Primitive (U := U) L P Q ∧ ExchangeTests D.F P Q ∧
    ValueTests D.F D.F P Q ∧ ValueTests D.F D.G P Q

/-- This last condition involves scalar identities. Existence of
normalized choices alone follows from normalized_tables. -/
def Coherent (L : Label n → LWModule U.V) : Prop :=
  ∃ D : Normalized (U := U) L, ∃ P Q, Matches D P Q

variable (src : Canonical.Subdivision.Copy U X L (H n n))
    (dst : Canonical.Subdivision.Copy U Y L (H n 1))
    (sx : X.V.IsSimple) (sy : Y.V.IsSimple) (r : Residues (U := U) L)
    (dim : Dimensions (U := U) L) (su : StronglyRational U.V)
    (grid : SplitFusion (U := U) L) (pos : ∀ x, (L x).h.re ≤ 0 → x = 0)
include src dst sx sy r dim su grid pos

theorem Coherent.one_coset (h : Coherent (U := U) L) : OneCoset (U := U) L := by
  obtain ⟨D,P,Q,p,a,b,c⟩ := h
  let T : FiniteTests (U := U) L :=
    ⟨D.F,D.G,D.units,D.acting,D.receiving,D.right,D.live,D.live',P,Q,
     ⟨_,trace_of_axes src dst sx sy r dim p⟩,a,b,c⟩
  exact T.one_coset su grid dim src r pos

theorem Coherent.mirror (h : Coherent (U := U) L)
    (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) : Mirror U L :=
  single_mirror grid (h.one_coset src dst sx sy r dim su grid pos) quiet weight

#print axioms Coherent.one_coset
#print axioms Coherent.mirror
end MonsterRoute.Reflection.Single.Series
end
