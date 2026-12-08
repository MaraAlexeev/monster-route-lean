import FoldFour
import ExchangeFixed
import BoundedPair

/-! Ordered association for two moving states on the original row,
tested against the opposite phase. All four external states here are
quasi-primary. The cutoff is independent of both free mode indices. -/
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
variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)


theorem moving_four
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (nonneg : 0 ≤ s.w.re)
    {a t c : ℤ} {d : ℕ} {y w : B} {u v : A}
    (ay : y ∈ W.grading a) (hy : W.L 1 y = 0)
    (mw : w ∈ W.grading t) (hw : W.L 1 w = 0) (bw : w ∈ part z b)
    (cu : u ∈ V.grading c) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0)
    (l K M : ℤ) (ok : Residue.Allowed (g^i) n v K)
    (high : (a+c)*(n:ℤ) ≤ K)
    (wt : K+M = (a+t+c-d-2-l)*n)
    (S : ℕ → (orbifold (Subgroup.zpowers g)).carrier) (ys : ∀ j, e.f (S j) = W.smul y (l+j) w)
    (T : ℕ → (orbifold (Subgroup.zpowers g)).carrier) (vt : ∀ j, (T j).val = V.smul v (l+c+d-a-t+j) u) :
    J l (-1) (fun j => F.form ((Z).val ((K:ℂ)/n+l-j) y
      ((outgoing axis per (-1)).val ((M:ℂ)/n+j) w u)) v) =
      J ((K:ℂ)/n) 1 (fun j => F.form (V.smul (S j).val (a+t+c-d-2-l-j) u) v) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  let L := l+c+d-a-t
  let B := t-a-c+d
  let k := K+B*n
  have total : k+M = (2*t-2-l)*n := by
    unfold k B
    linear_combination wt
  have pn : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  have cut : ∀ q ≥ k, s.twist.YM v q (P w) = 0 := by
    intro q hq
    refine Recovery.weight_stop pos pn s.twist
      (low := 0) (fun h live => nonneg.trans (s.low h live)) dv (axis_weight axis mw) q ?_
    unfold Recovery.bound
    apply Int.ceil_le.mpr
    rw [Complex.intCast_re,sub_zero]
    have t' : ((t:ℤ)+d)*n ≤ k := by unfold k B;linear_combination high
    rw [mul_comm]
    exact_mod_cast t'.trans hq
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have weight : (K:ℂ)/n+(M:ℂ)/n+l = (a:ℂ)+t+c-d-2 := by
    rw [← add_div,← Int.cast_add,wt,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ nn]
    push_cast
    ring
  have ratio : (k:ℂ)/n = (K:ℂ)/n+t-a-c+d := by
    unfold k
    rw [Residue.shift_ratio]
    unfold B
    push_cast
    ring
  rw [fold_four (a := a) axis per iv rd iq rq hy mw hw cu hu dv hv l L _ _ _ rfl weight ratio,
    horizontal_fixed axis (ok.shift B) u y w bw L M (2*t-2-l) total cut T vt]
  have e' := exchange_fixed (sourceInclusion g) e iv iq norm ay hy mw hw cu hu dv hv
    l L S T ys vt ((k:ℂ)/n) ((K:ℂ)/n) (by rw [ratio];unfold L;push_cast;ring)
  refine Eq.trans ?_ (e'.trans ?_)
  · apply congrArg (turn ((t:ℂ)+c) • ·)
    refine Jet.congr fun j => ?_
    rw [show 2*t-2-l-(j:ℤ) = 2*t-2-(l+j) by ring]
  refine Jet.congr fun j => ?_
  rw [show 2*c-2-(L+(j:ℤ)) = a+t+c-d-2-l-j by unfold L;ring]
  rfl

#print axioms moving_four
end MonsterRoute.PowerSectors.Desc
end
