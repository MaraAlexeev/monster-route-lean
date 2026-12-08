import PrimaryFits

/-! Remove both quasi-primary restrictions on the inserted pair.
The same outer cutoff works for all collision orders. -/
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

variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)

theorem inserted_fits
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    (fx : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (R : B →ₗ[ℂ] A) (back : ∀ v, R (e.f v) = v.val)
    (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (one : ∀ x, x ∈ W.grading 1 → W.L 1 x = 0)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {h : ℂ} (nh : h ≠ 0) {j : ℕ} (phase : h^i = Fractional.root n ^ j)
    {a t c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (by' : y ∈ part z b⁻¹)
    (tw : w ∈ W.grading t) (bw : w ∈ part z b)
    (cu : u ∈ V.grading c) (bu : u ∈ part g h⁻¹) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (bv : v ∈ part g h) (hv : V.L 1 v = 0) :
    PairMatch (Z) (outgoing axis per (-1)) R F j y w u v a t c d := by
  let D := fun a y t w => PairMatch (Z) (outgoing axis per (-1)) R F j y w u v a t c d
  have base (m x) (mx : x ∈ W.grading m) (bx : x ∈ part z b⁻¹) (hx : W.L 1 x = 0) :
      D m x t w := by
    have first := fun p f pf bf hf =>
      primary_fits axis per iv rd iq rq norm nonneg fx R back nb nh phase mx bx hx
        (show f ∈ W.grading p from pf) bf hf cu bu hu dv bv hv
    exact phase_induction pos pz nb rb one (D := D m x) first
      (fun p f _ pf bf hf _ _ ih => (first p f pf bf hf).add_w (PairMatch.dw comm ih)) t w tw bw
  exact phase_induction pos pz (inv_ne_zero nb) (by rw [inv_pow,rb,inv_one]) one
    (D := fun m x => D m x t w) base
    (fun m x _ mx bx hx _ _ ih => PairMatch.add_y (base m x mx bx hx) (PairMatch.dy ih)) a y ay by'

#print axioms inserted_fits
end MonsterRoute.PowerSectors.Desc
end
