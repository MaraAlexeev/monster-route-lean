import ExchangeFour
import ResidueBounds

/-! In the horizontal order both fields act on the original twist
row, so the required association is already a theorem. -/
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


include pos in
theorem horizontal_order {v : A} {k : ℤ} (ok : Residue.Allowed (g^i) n v k)
    (u : A) (x : s.carrier) (l m : ℤ)
    (high : ∀ t ≥ k, s.twist.YM v t x = 0) (f : s.carrier →ₗ[ℂ] ℂ) :
    Residue.P n s.twist.YM f v u x l k m =
      Residue.I n V s.twist.YM f v u x l k m := by
  let _ : NeZero n := ⟨pos.ne'⟩
  obtain ⟨a,p,r⟩ := ok
  have e := (Residue.translated (V := V) (n := n) (f := f) s.twist.truncation v u x l k m).mp
    ((Native.project _ _ s.twist.truncation _ _ _ _ _ _).mpr
      (congrArg f (s.twist.jacobi a v p u x l k m r)))
  have z : Residue.P n s.twist.YM f u v x l m k = 0 := by
    unfold Residue.P
    refine (Jet.congr fun j => ?_).trans (Jet.zero _ _)
    rw [high _ (le_add_of_nonneg_right (by positivity)),map_zero,map_zero]
  rwa [z,smul_zero,sub_zero] at e

include axis in
theorem horizontal_fixed {v : A} {k : ℤ} (ok : Residue.Allowed (g^i) n v k)
    (u : A) (y w : B) (bw : w ∈ part z b) (l m p : ℤ)
    (total : k+m = p*n)
    (high : ∀ t ≥ k, s.twist.YM v t (P w) = 0)
    (T : ℕ → (orbifold (Subgroup.zpowers g)).carrier) (vt : ∀ j, (T j).val = V.smul v (l+j) u) :
    J l (-1) (horizontalPair (P := P) (Q := Q) H y w u v ((m:ℂ)/n) ((k:ℂ)/n+l)) =
      J ((k:ℂ)/n) 1 (fun j => Q.form y (W.smul (e.f (T j)) (p-j) w)) := by
  let _ : NeZero n := ⟨pos.ne'⟩
  have eq := horizontal_order (s := s) (pos := pos) ok u (P w) l m high ((Q.form y).comp H.toLinearMap)
  unfold Residue.P Residue.I at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Jet.congr fun j => ?_
    have a : (((l*n+k-j*n:ℤ):ℂ)/n) = (k:ℂ)/n+l-j := by
      rw [show l*(n:ℤ)+k-j*n = k+(l-j)*n by ring,Residue.shift_ratio,Int.cast_sub,Int.cast_natCast]
      ring
    have b := Residue.shift_ratio (n := n) m j
    rw [Int.cast_natCast] at b
    rw [horizontalPair,← a,← b,on_grid pos,on_grid pos]
    rfl
  refine Jet.congr fun j => ?_
  have ph : W.smul (e.f (T j)) (p-j) w ∈ part z b := by
    simpa only [one_mul] using multiply (fixed.mpr (axis.fixed (T j))) bw (p-j)
  simp only [LinearMap.comp_apply]
  rw [← vt,total,show p*(n:ℤ)-j*n = n*(p-j) by ring,← axis.act (T j),axis.back _ ph]

#print axioms horizontal_fixed
end MonsterRoute.PowerSectors.Desc
end
