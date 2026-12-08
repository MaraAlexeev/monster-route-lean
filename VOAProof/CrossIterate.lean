import CrossBinomial
import OrdinarySkew
import ReturnWeights

/-! Reverse the two insertions on the iterate side of Jacobi.
One belongs to the fixed algebra and the other may move the row. -/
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


open VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))

theorem cross_sign (l : ℤ) (i j : ℕ) :
    sgn (-(l+i)-1-j) * (-1:ℂ)^j = -negOnePow l * (-1:ℂ)^i := by
  have h : sgn (-l-1) = -negOnePow l := by
    rw [show -l-1 = -(l+1) by ring,show sgn (-(l+1)) = sgn (l+1) by simp only [sgn,even_neg],sgn_succ]
    rfl
  have a := skew_sign 0 l 0
  simp only [Nat.cast_zero,sub_zero,pow_zero,mul_one,h] at a
  have sq : ((-1:ℂ)^j)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [show -(l+(i:ℤ))-1-j = -l-1-((i+j:ℕ):ℤ) by push_cast; ring,
    skew_sign 0,← a,pow_add,mul_assoc, mul_assoc ((-1:ℂ)^i),← pow_two,sq,mul_one]

theorem io_derivatives (t : ℂ) (u : B) (x : s.carrier) (j : ℕ) :
    Z.val t ((W.L (-1)^j) u) x =
      ((-1:ℂ)^j * ∏ k ∈ range j, (t-k)) • Z.val (t-j) u x := by
  have same : (along e).Lm1 = W.L (-1) := by
    ext w
    change W.smul (e.f (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 w = _
    rw [e.conformal]
    rfl
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,End.mul_apply,ih,← same,Z.property.L_neg_one,LinearMap.smul_apply,
      smul_smul,prod_range_succ,pow_succ,Nat.cast_succ,← sub_sub]
    congr 1
    ring

theorem flipped_term (u v : B) (x : s.carrier) (l : ℤ) (t : ℂ)
    (N : ℕ) (stop : ∀ j ≥ N, W.smul v (l+j) u = 0) (i : ℕ) :
    Z.val (t-i) (W.smul u (l+i) v) x =
      (-negOnePow l) • ∑ j ∈ range N,
        ((-1:ℂ)^i * cbinom (t-i) j) •
          Z.val (t-((i+j:ℕ):ℂ)) (W.smul v (l+((i+j:ℕ):ℤ)) u) x := by
  let f := (Z.val (t-i)).flip x
  change f (W.smul u (l+i) v) = _
  rw [skew_mode,map_finsum f (skew_summand_finite W u v (l+i))]
  have val (j : ℕ) :
      f (((j.factorial:ℂ)⁻¹) • sgn (-(l+i)-1-j) •
        (W.toPreVertexAlgebra.T^j) (W.Y v (-(l+i)-1-j) u)) =
      (-negOnePow l) • (((-1:ℂ)^i * cbinom (t-i) j) •
        Z.val (t-((i+j:ℕ):ℂ)) (W.smul v (l+((i+j:ℕ):ℤ)) u) x) := by
    rw [map_smul,map_smul,T_eq_Lneg1,Y_apply_eq_smul,
      show -(-(l+(i:ℤ))-1-j)-1 = l+((i+j:ℕ):ℤ) by push_cast; ring]
    unfold f
    rw [LinearMap.flip_apply,io_derivatives,Nat.cast_add,Nat.cast_add,← sub_sub,
      smul_smul,smul_smul,smul_smul,cbinom]
    congr 1
    rw [div_eq_mul_inv]
    linear_combination ((j.factorial:ℂ)⁻¹ * ∏ k ∈ range j, (t-i-k)) * cross_sign l i j
  simp_rw [val]
  rw [smul_sum,finsum_nat_eq_sum_range N]
  intro j hj
  rw [stop _ (by omega),map_zero,LinearMap.zero_apply,smul_zero,smul_zero]

theorem flipped_iterate (u v : B) (x : s.carrier) (l q : ℤ) (K : ℂ) :
    (∑ᶠ i : ℕ, cbinom K i • Z.val (K+q-i) (W.smul u (l+i) v) x) =
      (-negOnePow l) • ∑ᶠ i : ℕ, cbinom (q:ℂ) i • Z.val (K+q-i) (W.smul v (l+i) u) x := by
  obtain ⟨a,ha⟩ := W.toPreVertexAlgebra.smul_eventually_zero u v
  obtain ⟨b,hb⟩ := W.toPreVertexAlgebra.smul_eventually_zero v u
  let N := (max a b-l).toNat
  have stop (i : ℕ) (hi : N ≤ i) : W.smul v (l+i) u = 0 := hb _ (by unfold N at hi; omega)
  let f (i : ℕ) := Z.val (K+q-i) (W.smul v (l+i) u) x
  have cut (i : ℕ) (hi : N ≤ i) : f i = 0 := by
    unfold f
    rw [stop i hi,map_zero,LinearMap.zero_apply]
  rw [finsum_nat_eq_sum_range N _ (fun i hi => by
      rw [ha _ (by unfold N at hi; omega),map_zero,LinearMap.zero_apply,smul_zero]),
    finsum_nat_eq_sum_range N _ (fun i hi => by
      rw [stop i hi,map_zero,LinearMap.zero_apply,smul_zero]),
    ← reverse_sum K (q:ℂ) f N cut,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [flipped_term Z u v x l _ N stop,smul_comm]

#print axioms flipped_iterate
end MonsterRoute.PowerSectors.Desc
end
