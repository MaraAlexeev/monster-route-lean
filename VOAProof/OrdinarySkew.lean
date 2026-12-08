import SwapExpansion
import VerticalSeries
import VOA.Core.InvariantFormFHL

/-! On integral modes, the logarithmic skew convention agrees with
ordinary VOA skew symmetry for every branch. -/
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

theorem turn_int (d : ℤ) : turn (d:ℂ) = (-1:ℂ)^d := by
  rw [turn,mul_comm,Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem skew_sign (p q : ℤ) (j : ℕ) :
    sgn (-q-1-j) = omegaPhase p (q:ℂ) * (-1:ℂ)^j := by
  have step (t : ℤ) : sgn (t-1) = -sgn t := by
    have a := sgn_succ (t-1)
    rw [sub_add_cancel] at a
    rw [a,neg_neg]
  induction j with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,pow_zero,mul_one]
    refine Int.inductionOn' q (-1) (by norm_num [sgn,omegaPhase]) ?_ ?_
    · intro i _ ih
      rw [show -(i+1)-1 = (-i-1)-1 by ring,step,ih,Int.cast_add,Int.cast_one,omegaPhase_succ]
    · intro i _ ih
      have h := omegaPhase_succ p ((i:ℂ)-1)
      rw [sub_add_cancel] at h
      rw [show -(i-1)-1 = (-i-1)+1 by ring,sgn_succ,ih,Int.cast_sub,Int.cast_one,h,neg_neg]
  | succ j ih =>
    rw [Nat.cast_succ,← sub_sub,step,ih,pow_succ]
    ring

theorem ordinary_skew (W : VertexOperatorAlgebra B) (p q : ℤ) (u v : B)
    (f : B →ₗ[ℂ] ℂ) (J : ℕ) (kill : ∀ j ≥ J, ∀ w, f ((W.L (-1)^j) w) = 0) :
    f (W.smul u q v) = omegaPhase p (q:ℂ) •
      ∑ j ∈ range J, coeff j • f ((W.L (-1)^j) (W.smul v (q+j) u)) := by
  rw [skew_mode,map_finsum f (skew_summand_finite W u v q),
    finsum_eq_sum_of_support_subset _ (s := range J)]
  · simp only [smul_eq_mul,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,T_eq_Lneg1,Y_apply_eq_smul,
      show -(-q-1-(j:ℤ))-1 = q+j by ring,skew_sign p,coeff,smul_eq_mul,smul_eq_mul]
    ring
  · intro j hj
    by_contra h
    have ge : J ≤ j := le_of_not_gt (fun a => h (mem_range.mpr a))
    apply hj
    dsimp only
    rw [map_smul,map_smul,T_eq_Lneg1,kill j ge,smul_zero,smul_zero]

#print axioms ordinary_skew
end MonsterRoute.PowerSectors.Desc
end
