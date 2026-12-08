import OutgoingProducts
import AllReturns
import CrossBinomial

/-! With quasi-primary external states the lowering operator walks
along the outgoing coefficients. Its divided powers have explicit
binomial coefficients even for fractional indices. -/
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


theorem lower_out {m : ℤ} {w : B} {u : A}
    (mw : w ∈ W.grading m) (hw : W.L 1 w = 0) (hu : V.L 1 u = 0) (q : ℂ) :
    lower s ((outgoing axis per (-1)).val q w u) =
      (2*m-q-2 : ℂ) • (outgoing axis per (-1)).val (q+1) w u := by
  let Y := outgoing axis per (-1)
  let t := (orbifoldVOA (Subgroup.zpowers g)).conformalVector
  have eq := Y.property.commutator t w u 2 q
  have low : mode ((fixedRow s pos).YM t) 2 = lower s := by
    change mode (restrictedY s t) 2 = _
    rw [restricted_mode]
    rfl
  have a : mode ((fixedSource g).YM t) 2 u = 0 := hu
  have act (i : ℤ) : mode ((along e).YM t) i w = W.smul W.conformalVector i w := by
    change W.smul (e.f t) i w = _
    unfold t
    rw [e.conformal]
  rw [low,a,map_zero,sub_zero] at eq
  refine eq.trans ?_
  have zero : W.smul W.conformalVector 2 w = 0 := hw
  have one : W.smul W.conformalVector 1 w = (m:ℂ) • w := W.L_zero_grading _ mw
  have neg : W.smul W.conformalVector 0 w = (along e).Lm1 w := (act 0).symm
  rw [finsum_eq_sum_of_support_subset _ (s := ({0,1}:Finset ℤ))]
  · have c : cbz 2 1 = 2 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 2 by omega)
    rw [sum_insert (by simp),sum_singleton,act,act,neg,one,Y.property.L_neg_one,
      LinearMap.smul_apply,map_smul,LinearMap.smul_apply,c,cbz_zero,one_smul]
    push_cast
    rw [show 2+q-0-1 = q+1 by ring,show 2+q-1 = q+1 by ring]
    change _ = _ • Y.val (q+1) w u
    module
  intro i hi
  by_contra out
  apply hi
  have nz : i ≠ 0 := fun h => out (show i ∈ ({0,1}:Finset ℤ) by simp [h])
  have no : i ≠ 1 := fun h => out (show i ∈ ({0,1}:Finset ℤ) by simp [h])
  dsimp only
  rcases lt_trichotomy i 2 with lt|rfl|gt
  · rw [cbz_apply_neg _ (by omega : i < 0),zero_smul]
  · rw [act,zero,map_zero,LinearMap.zero_apply,smul_zero]
  · rw [cbz_eq_zero_of_lt (by omega) gt,zero_smul]

theorem lower_out_pow {m : ℤ} {w : B} {u : A}
    (mw : w ∈ W.grading m) (hw : W.L 1 w = 0) (hu : V.L 1 u = 0) (q : ℂ) (j : ℕ) :
    ((j.factorial:ℂ)⁻¹) • ((lower s)^j) ((outgoing axis per (-1)).val q w u) =
      cbinom (2*m-q-2) j • (outgoing axis per (-1)).val (q+j) w u := by
  have e : ((lower s)^j) ((outgoing axis per (-1)).val q w u) =
      (∏ i ∈ range j, (2*(m:ℂ)-q-2-i)) • (outgoing axis per (-1)).val (q+j) w u := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,lower_out axis per mw hw hu,
        smul_smul,prod_range_succ,Nat.cast_succ,← add_assoc,
        show 2*(m:ℂ)-(q+j)-2 = 2*m-q-2-j by ring]
  rw [e,smul_smul,cbinom,div_eq_mul_inv,mul_comm]

#print axioms lower_out_pow
end MonsterRoute.PowerSectors.Desc
end
