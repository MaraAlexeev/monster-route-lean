import ProbePhase
import NeutralExpand

/-! Every probe of a fixed insertion gives exactly the known
answer on every column. No compatibility of moving products
is assumed. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

variable (row : Row s r) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ v, z (e.f v) = e.f v)
    (c : ℕ) (align : b^c = (Fractional.root n ^ j.val)^i)
    (low : ℝ) (nonpos : low ≤ 0) (below : low ≤ s.w.re)
local notation "X" => fixedRow s pos

theorem fixed_piece (row' : Row s r) (v : (orbifold (Subgroup.zpowers g)).carrier)
    (q : ℤ) {x} (jx : x ∈ piece s r j) :
    mode ((X).YM v) q x ∈ piece s r j := by
  change mode (restrictedY s v) q x ∈ piece s r j
  apply End.mem_eigenspace_iff.mpr
  rw [restricted_mode,row'.lift.act,v.property g (Subgroup.mem_zpowers g),
    End.mem_eigenspace_iff.mp jx,map_smul]

variable {per : g^n = 1}
include per row pz nb rb fx align nonpos below in
theorem Reader.fixed_test {m : ℤ} {v : (orbifold (Subgroup.zpowers g)).carrier}
    (mv : v ∈ (orbifoldVOA (Subgroup.zpowers g)).grading m)
    {h x} (wx : x ∈ s.twist.weight h) (jx : x ∈ piece s r j) (q l : ℤ) :
    bounded W n (D.index*c) (singles Z z b) D.u (D.degree+m)
      (bound n low h D.degree) (bound n low h m) l (q*n) (e.f v) x =
        Z.val ((l:ℂ)/n) D.u (mode ((X).YM v) q x) := by
  rw [bounded]
  split
  next _ =>
    let t := max 0 (bound n low h D.degree-l)
    let K := l+t*n
    have ge : t ≤ t*(n:ℤ) := le_mul_of_one_le_right (by unfold t; omega) (by omega)
    have cu (a : ℕ) : Z.val ((K:ℂ)/n+a) D.u x = 0 := by
      rw [← Int.cast_natCast a,← grid_shift pos]
      apply D.probe_stop wx nonpos
      have nn : 0 ≤ (a:ℤ)*n := by positivity
      unfold K
      unfold t at *
      omega
    have cv (k : ℤ) (hk : bound n low h m ≤ k*n) : mode ((X).YM v) k x = 0 := by
      change mode (restrictedY s v) k x = 0
      rw [restricted_mode]
      exact weight_stop pos (show (g^i)^n = 1 by rw [pow_right_comm,per,one_pow])
        s.twist (fun w ne => below.trans (s.low w ne)) ((sourceInclusion g).grade _ mv) wx _ hk
    change expandMap W n (singles Z z b) D.u _ K _ _ (-t) _ (e.f v) x = _
    rw [eval_expand,neutral_expand Z nb fx D.phase v _ _ _ _
      (product_stop D.hom (e.grade _ mv)) cu cv _ _ _ (by omega)]
    unfold K
    rw [grid_shift pos,Int.cast_neg,show -(t:ℂ)+((l:ℂ)/n+t) = (l:ℂ)/n by ring]
  next miss =>
    rw [D.test_support row pz nb rb c align (fixed_piece row v q jx) l miss]
    rfl

#print axioms Reader.fixed_test
end MonsterRoute.PowerSectors.Desc
end
