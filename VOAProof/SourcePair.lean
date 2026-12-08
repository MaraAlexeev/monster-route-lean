import InsertedPair
import TotalTranslation

/-! The source state can also be any descendant. -/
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
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

theorem PairMatch.du {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos)}
    {R : B →ₗ[ℂ] A} (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    {y w : B} {u v : A} (hv : V.L 1 v = 0) {a t c d : ℤ} {j : ℕ}
    (h : PairMatch Z O R F j y w u v a t (c-1) d) :
    PairMatch Z O R F j y w (V.L (-1) u) v a t c d := by
  have first := PairMatch.dy (a := a+1) (show
    PairMatch Z O R F j y w u v (a+1-1) t (c-1) d from by simpa only [add_sub_cancel_right] using h)
  have second := PairMatch.dw comm (t := t+1) (show
    PairMatch Z O R F j y w u v a (t+1-1) (c-1) d from by simpa only [add_sub_cancel_right] using h)
  intro l p K ok high wt
  have x := ordered_total_D (F := F) Z O y w u hv l p ((K:ℂ)/n)
  have z := fused_total_D (F := F) R comm y w u hv l p ((K:ℂ)/n)
  rw [first l p K ok (by nlinarith) (by omega),second l p K ok (by nlinarith) (by omega)] at x
  exact add_left_cancel (x.trans z.symm)

variable {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)

variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)

theorem source_fits
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    (fx : ∀ x, z x = x ↔ x ∈ LinearMap.range e.f)
    (R : B →ₗ[ℂ] A) (back : ∀ v, R (e.f v) = v.val)
    (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (oneV : ∀ x, x ∈ V.grading 1 → V.L 1 x = 0)
    (one : ∀ x, x ∈ W.grading 1 → W.L 1 x = 0)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    {h : ℂ} (nh : h ≠ 0) (rh : h^n = 1) {j : ℕ} (phase : h^i = Fractional.root n ^ j)
    {a t c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (by' : y ∈ part z b⁻¹)
    (tw : w ∈ W.grading t) (bw : w ∈ part z b)
    (cu : u ∈ V.grading c) (bu : u ∈ part g h⁻¹)
    (dv : v ∈ V.grading d) (bv : v ∈ part g h) (hv : V.L 1 v = 0) :
    PairMatch (Z) (outgoing axis per (-1)) R F j y w u v a t c d := by

  have base (m x) (mx : x ∈ V.grading m) (bx : x ∈ part g h⁻¹) (hx : V.L 1 x = 0) :=
    inserted_fits axis per iv rd iq rq norm nonneg fx R back comm one pz nb rb nh phase
      ay by' tw bw mx bx hx dv bv hv
  exact phase_induction pos per (inv_ne_zero nh) (by rw [inv_pow,rh,inv_one]) oneV
    (D := fun m x => PairMatch (Z) (outgoing axis per (-1)) R F j y w x v a t m d) base
    (fun m x _ mx bx hx _ _ ih => PairMatch.add_u (base m x mx bx hx) (PairMatch.du comm hv ih))
    c u cu bu

#print axioms source_fits
end MonsterRoute.PowerSectors.Desc
end
