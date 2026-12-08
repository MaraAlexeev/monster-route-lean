import ContractPair
import CommonForm

/-! After contracting either pair, both matrix coefficients can
be read in the common algebra. Normalization fixes the scalar. -/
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
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

open Fractional.Jet (J)

variable {E : Type} [AddCommGroup E] [Module ℂ E] {R : VertexOperatorAlgebra E}

theorem exchange_fixed (j : Inclusion R V) (f : Inclusion R W)
    (iv : F.IsFullyInvariant) (iq : Q.IsFullyInvariant)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    {a m c d : ℤ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (hy : W.L 1 y = 0)
    (mw : w ∈ W.grading m) (hw : W.L 1 w = 0)
    (cu : u ∈ V.grading c) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0)
    (l L : ℤ) (S T : ℕ → E)
    (ys : ∀ i, f.f (S i) = W.smul y (l+i) w)
    (vt : ∀ i, j.f (T i) = V.smul v (L+i) u)
    (X Y : ℂ) (align : 2*d-L-2-X = (2*a-l-2-Y : ℂ)) :
    turn ((m:ℂ)+c) • J X 1 (fun i => Q.form y (W.smul (f.f (T i)) (2*m-2-(l+i)) w)) =
      J Y 1 (fun i => F.form (V.smul (j.f (S i)) (2*c-2-(L+i)) u) v) := by
  have t : Lowers W (fun i => f.f (T i)) (2*d-L-2) := by
    rw [lowers_along,← lowers_along j]
    simpa only [vt] using lowers_modes dv hv hu L
  have s : Lowers V (fun i => j.f (S i)) (2*a-l-2) := by
    rw [lowers_along,← lowers_along f]
    simpa only [ys] using lowers_modes ay hy hw l
  have h := contract_sum (flipped_pair iq) (direct_pair iq) mw hw hy t l X
  change J X 1 (fun i => Q.form y (W.smul (f.f (T i)) (2*m-2-(l+i)) w)) =
    negOnePow m • J (2*d-L-2-X) (-1) (fun i => Q.form (W.smul y (l+i) w) (f.f (T i))) at h
  rw [h,contract_sum (direct_pair iv) (flipped_pair iv) cu hu hv s L Y,align,smul_smul]
  have sign : turn ((m:ℂ)+c) * negOnePow m = negOnePow c := by
    rw [← Int.cast_add,turn_int,← VOA.Huang.LiRegular.negOnePow_eq_zpow,negOnePow_add,
      mul_right_comm,show negOnePow m * negOnePow m = 1 from sgn_mul_self m,one_mul]
  rw [sign]
  apply congrArg (negOnePow c • ·)
  refine Jet.congr fun i => ?_
  rw [← ys,← vt]
  exact (common_form j f iv iq norm _ _).symm

#print axioms exchange_fixed
end MonsterRoute.PowerSectors.Desc
end
