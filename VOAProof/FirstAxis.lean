import FirstExpansion
import OrdinarySkew

/-! On the common column the first rotation is ordinary multiplication
in the destination, tested against any homogeneous vector. -/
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


open VOA.LogTensor
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
local notation "U" => orbifoldVOA (Subgroup.zpowers g)

structure AxisData (e : ExtendsFixed g W) (z : Aut W) (b : ℂ)
    (s : Sample (g^i) n) (r : End ℂ s.carrier) (P : B →ₗ[ℂ] s.carrier)
    (pos : 0 < n) (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule) : Prop where
  pass : Passage s r P z b
  fixed : ∀ u, z (e.f u) = e.f u
  act : ∀ u j x, P (W.smul (e.f u) j x) = s.twist.YM u.val ((n:ℤ)*j) (P x)
  neutral : ∀ w, r (P w) = P w
  back : ∀ w ∈ part z b, H.toLinearMap (P w) = w

variable (axis : AxisData e z b s r P pos H)
include axis

theorem axis_weight {w d} (dw : w ∈ W.grading d) : P w ∈ s.twist.weight (d:ℂ) := by
  have eq := axis.pass.stress w 0
  rw [W.L_zero_grading w dw,map_smul,zero_add,one_mul] at eq
  rw [Fractional.weight_iff]
  exact eq.symm

theorem axis_lower (w : B) (t : ℕ) : (lower s^t) (P w) = P ((W.L 1^t) w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',End.mul_apply,ih,pow_succ' (W.L 1),End.mul_apply,axis.pass.stress]
    rfl

theorem axis_horizontal (u : (orbifold (Subgroup.zpowers g)).carrier) {w} (bw : w ∈ part z b) (q : ℤ) :
    H.toLinearMap (horizontal s (q:ℂ) u.val (P w)) = W.smul (e.f u) q w := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have bw' : W.smul (e.f u) q w ∈ part z b := by
    simpa only [one_mul] using multiply (fixed.mpr (axis.fixed u)) bw q
  have eq : (((n:ℤ)*q:ℤ):ℂ)/n = q := by push_cast; field_simp
  have a := on_grid (s := s) pos ((n:ℤ)*q) u.val
  rw [eq] at a
  rw [a,← axis.act,axis.back _ bw']

theorem first_axis (per : g^n = 1) (p : ℤ) (Q : InvariantForm W)
    {m y} (my : y ∈ W.grading m) {w} (bw : w ∈ part z b) (u : (orbifold (Subgroup.zpowers g)).carrier) (q : ℤ) :
    Q.form y ((firstSwap pos per H p).val (q:ℂ) 0 (P w) u.val) =
      Q.form y (W.smul w q (e.f u)) := by
  have trans : Lm1 (along e).toWeakModule = W.L (-1) := by
    ext v
    change W.smul (e.f (U).conformalVector) 0 v = _
    rw [e.conformal]
    rfl
  have kill (j : ℕ) (hj : j ≥ m.toNat+1) (v : B) :
      Q.form y ((W.L (-1)^j) v) = 0 := by
    rw [move_left,W.L_one_pow_eq_zero my (by omega),map_zero,LinearMap.zero_apply]
  rw [firstSwap,skew_expansion _ _ (fun _ _ => map_zero H.toLinearMap) _ _ (m.toNat+1)
    (by rw [trans]; exact kill),ordinary_skew W p q w _ _ _ kill]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [trans,postcompose_apply]
  have t := axis_horizontal axis u bw (q+j)
  rw [Int.cast_add,Int.cast_natCast] at t
  change coeff j • Q.form y ((W.L (-1)^j)
    (H.toLinearMap (horizontal s ((q:ℂ)+j) u.val (P w)))) = _
  rw [t]

#print axioms first_axis
end MonsterRoute.PowerSectors.Desc
end
