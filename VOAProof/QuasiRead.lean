import QuasiWard

/-! Apply the first interchange to an outgoing coefficient.
Translation in its output is differentiation in the next input.
The two alternating signs cancel. -/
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


variable (H)
local notation "S" => firstSwap pos per H 0

theorem primary_read {y} (short : W.L 1 y = 0) (x : s.carrier) (v : A) (k : ℂ) :
    Q.form y ((S).val k 0 x v) =
      omegaPhase 0 k • Q.form y (H.toLinearMap (horizontal s k v x)) := by
  have kill (w : B) : Q.form y (Lm1 (along e).toWeakModule w) = 0 := by
    have eq : Lm1 (along e).toWeakModule w = W.L (-1) w := by
      change W.smul (e.f (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 w = _
      rw [e.conformal]
      rfl
    have t := Q.virasoro_adj 1 y w
    rw [short,map_zero,LinearMap.zero_apply] at t
    rw [eq]
    exact t.symm
  unfold firstSwap
  rw [skew_test _ _ _ _ _ kill,postcompose_apply]
  · rfl
  · intro q j
    exact map_zero H.toLinearMap

theorem swap_translates (k : ℂ) (x : s.carrier) (v : A) (r : ℕ) :
    sc r • (S).val k 0 ((Lm1 (fixedRow s pos).toWeakModule ^ r) x) v =
      cbinom k r • (S).val (k-r) 0 x v := by
  let Z := ordEquiv (fixedRow s pos) (fixedSource g) (along e) S
  have eq : Z.val k (((fixedRow s pos).Lm1 ^ r) x) v =
      ((-1:ℂ)^r * ∏ i ∈ range r, (k-i)) • Z.val (k-r) x v := by
    induction r generalizing x with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,End.mul_apply,ih,Z.property.L_neg_one,LinearMap.smul_apply,
        smul_smul,prod_range_succ,pow_succ,Nat.cast_succ,← sub_sub]
      congr 1
      ring
  change sc r • Z.val k (((fixedRow s pos).Lm1 ^ r) x) v = cbinom k r • Z.val (k-r) x v
  rw [eq,smul_smul]
  congr 1
  have one : (-1:ℂ)^r * (-1:ℂ)^r = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  unfold sc cbinom
  simp only [div_eq_mul_inv]
  linear_combination ((r.factorial:ℂ)⁻¹ * ∏ i ∈ range r, (k-i)) * one

def horizontalPair (y w : B) (u v : A) (q k : ℂ) (j : ℕ) :=
  Q.form y (H.toLinearMap (horizontal s (k-j) v (horizontal s (q+j) u (P w))))

theorem read_out {y : B} (hy : W.L 1 y = 0) (w : B) (u v : A) (q k : ℂ)
    {N : ℕ} (stop : ∀ t : ℕ, N ≤ t → horizontal s (q+t) u (P w) = 0) :
    Q.form y ((S).val k 0 ((outgoing axis per (-1)).val q w u) v) =
      omegaPhase (-1) q • ∑ j ∈ range N, (cbinom k j * omegaPhase 0 (k-j)) •
        horizontalPair (P := P) (Q := Q) H y w u v q k j := by
  let Y := horizontalIO s pos per
  have cut (j : ℕ) (hj : N ≤ j) : Y.val (q+j) 0 u (P w) = 0 := stop j hj
  change Q.form y ((S).val k 0 ((omegaEquiv _ _ _ (-1) Y).val q 0 (P w) u) v) = _
  rw [skew_plain Y (-1) (fun _ _ => rfl),Y.property.skewK_eq_sum _ _ _ _ _ N cut]
  simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
  apply congrArg (omegaPhase (-1) q • ·)
  refine sum_congr rfl fun j _ => ?_
  rw [← map_smul (Q.form y),swap_translates, map_smul,primary_read H per hy,mul_smul]
  rfl

#print axioms read_out
end MonsterRoute.PowerSectors.Desc
end
