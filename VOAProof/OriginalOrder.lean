import ActualPair
import OrderedGrid
import OutCell

/-! The ordered identity with the prescribed returns on both sides,
for an arbitrary pair of opposite charges on the original row. -/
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

include C in
theorem original_order {a t c : ℤ} {y w : B} (ay : y ∈ W.grading a)
    (by' : y ∈ part T.z (T.a^i.val)⁻¹) (tw : w ∈ W.grading t) (bw : w ∈ part T.z (T.a^i.val))
    (x : T.cell j T.baseIndex) (cu : T.output j x ∈ V.grading c)
    {d : ℕ} (phase : ((Fractional.root n ^ j.val)⁻¹)^i.val = Fractional.root n ^ d)
    (l K q : ℤ) (ok : (K+d)%n = 0) (high : Recovery.bound n 0 (c:ℂ) a ≤ K) :
    Jet.J l (-1) (fun r => (T.rows i).Z.val (((l*n+K-r*n:ℤ):ℂ)/n) y
      (outCell i axis w x (q+r*n)).val) =
    Jet.J ((K:ℂ)/n) 1 (fun r => singles (T.rows T.baseIndex).Z T.z (T.a^T.baseIndex.val)
      (K+q-r*n) (W.smul y (l+r) w) x.val) := by
  obtain ⟨R,back,comm⟩ := neutral_pull T.pos T.period e T.fx
  have pr := Fractional.primitive T.pos
  have nh := inv_ne_zero (pow_ne_zero j.val (pr.ne_zero T.pos.ne'))
  have rh : ((Fractional.root n ^ j.val)⁻¹)^n = 1 := by
    rw [inv_pow,pow_right_comm,pr.pow_eq_one,one_pow,inv_one]
  rw [bound_integer] at high
  have eq := fun p => RowProducts.ordered axis T.per (T.rows i).law place
    forms.iv forms.rd forms.iq forms.rq forms.norm (T.rows i).low T.fx R back comm
    (fun _ hx => sv.L_one_grading_one_eq_zero hx) (fun _ hx => sw.L_one_grading_one_eq_zero hx)
    T.period (T.nz i) (T.root_eq i) nh rh phase ay by' tw bw cu
    (by rw [inv_inv];exact T.output_phase x) l p K ok high
  refine (ordered_grid (T.rows i).Z (O) R ay tw cu l K q eq).trans ?_
  refine Jet.congr fun r => ?_
  have fixed' : W.smul y (l+r) w ∈ part T.z 1 := by
    simpa only [inv_mul_cancel₀ (T.nz i)] using multiply by' bw (l+r)
  obtain ⟨v,hv⟩ := (T.fx _).mp (fixed.mp fixed')
  rw [← hv,back,base_read C sv.simple]

#print axioms original_order
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
