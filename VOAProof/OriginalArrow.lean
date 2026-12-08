import OriginalOrder
import DecodePair

/-! Identify the decoded column field on the original row. No joint
Jacobi identity for the candidate field is assumed. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
open Fractional.Recovery
namespace ReturnGrid
variable {T : ReturnGrid e n} {j : Fin n} (C : T.Column j)

variable (i : Fin n)
    {H : (fixedRow (T.rows i).X T.pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e T.z (T.a^i.val) (T.rows i).X (T.rows i).R (T.rows i).L T.pos H)
local notation "O" => outgoing axis T.per (-1)

variable (place : ∀ x, H.toLinearMap x ∈ part T.z (T.a^i.val) ∧
    (T.rows i).L (H.toLinearMap x) = projects (T.rows i).R n 1 x)
    (forms : T.MatchedForms) (sv : StronglyRational V) (sw : StronglyRational W)
include place forms sv sw

theorem original_arrow {t c : ℤ} {w : B}
    (tw : w ∈ W.grading t) (bw : w ∈ part T.z (T.a^i.val))
    (x : T.cell j T.baseIndex) (cu : T.output j x ∈ V.grading c) (q : ℤ) :
    (C.arrow i T.baseIndex q w x).val = (O).val ((q:ℂ)/n) w (T.output j x) := by
  let D := C.probe i
  let S := singles (T.rows T.baseIndex).Z T.z (T.a^T.baseIndex.val)
  have hx := T.reflect_weight x (h := (c:ℂ)) (by rwa [adjWeight_cast])
  change (D.interior (T.rows T.baseIndex).X C.c 0 S q
    (avg T.z n (T.a^i.val/T.a^0) w) x.val).val = (outCell i axis w x q).val
  rw [pow_zero T.a,div_one,avg_self T.pos (T.nz i) bw,D.on_weight _ _ _ _ tw hx]
  apply congrArg Subtype.val
  refine D.decode_pair C.c S x.val tw _ (outCell i axis w x)
    (out_weight i axis tw x cu) (out_cut i axis tw x cu) ?_ ?_ q
  · intro m q off
    exact D.test_support (T.rows i).law.row T.period (T.nz i) (T.root_eq i) C.c
      (by rw [pow_right_comm,C.align]) (outCell i axis w x q).property m off
  exact original_order C i axis place forms sv sw D.hom D.phase tw bw x cu (probe_alignment C i)

#print axioms original_arrow
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
