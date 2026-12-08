import QuasiWard
import VOA.Core.InvariantFormQPMatchGen

/-! Turn a matrix coefficient with two quasi-primary external states
into a pairing of their products with descendants of the insertion.
Both orientations of an invariant form are useful. -/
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


def PrimaryPair (V : VertexOperatorAlgebra A) (D : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) : Prop :=
  (∀ j x y, D ((V.L (-1)^j) x) y = D x ((V.L 1^j) y)) ∧
  ∀ (b : ℤ) w, w ∈ V.grading b → V.L 1 w = 0 → ∀ q x y,
    D (V.smul w q x) y = negOnePow b • D x (V.smul w (2*b-q-2) y)

theorem direct_pair (iv : F.IsFullyInvariant) : PrimaryPair V F.form := by
  refine ⟨move_right F,?_⟩
  intro b w mw hw q x y
  have e := iv b w mw q x y
  rw [sum_eq_single 0] at e
  · simpa [VOA.Huang.LiRegular.negOnePow_eq_zpow] using e
  · intro i _ ne
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    simp [pow_succ (V.L 1),End.mul_apply,hw,PreVertexAlgebra.smul_zero_left]
  · simp

theorem flipped_pair (iv : F.IsFullyInvariant) : PrimaryPair V F.form.flip := by
  refine ⟨fun j x y => move_left F j y x,?_⟩
  intro b w mw hw q x y
  change F.form y (V.smul w q x) = negOnePow b • F.form (V.smul w (2*b-q-2) y) x
  rw [(direct_pair iv).2 b w mw hw,show 2*b-(2*b-q-2)-2 = q by ring,smul_smul,
    show negOnePow b * negOnePow b = 1 from sgn_mul_self b,one_smul]

theorem primary_skew {D : A →ₗ[ℂ] A →ₗ[ℂ] ℂ} (law : PrimaryPair V D) (other : PrimaryPair V D.flip)
    {w y : A} {b : ℤ} (mw : w ∈ V.grading b) (hw : V.L 1 w = 0) (hy : V.L 1 y = 0)
    (T : A) (l : ℤ) :
    D (V.smul T (2*b-2-l) w) y =
      negOnePow b • ∑ᶠ j : ℕ, coeff j • D ((V.L 1^j) T) (V.smul y (l+j) w) := by
  let q := 2*b-2-l
  have kill (j : ℕ) (hj : 1 ≤ j) (x : A) : D.flip y ((V.L (-1)^j) x) = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    change D _ y = _
    rw [law.1,pow_succ,End.mul_apply,hy,map_zero,map_zero]
  have e := ordinary_skew V 0 q T w (D.flip y) 1 kill
  rw [sum_range_one] at e
  have t : D (V.smul T q w) y = omegaPhase 0 (q:ℂ) • D (V.smul w q T) y := by
    simpa [coeff] using e
  change D (V.smul T q w) y = _
  rw [t,law.2 b w mw hw,show 2*b-q-2 = l by unfold q;ring,V.skew_mode,
    map_finsum (D T) (skew_summand_finite V w y l),smul_finsum,smul_finsum,smul_finsum]
  have sign : omegaPhase 0 (q:ℂ) * omegaPhase 0 (l:ℂ) = 1 := by
    rw [omegaPhase,omegaPhase,← Complex.exp_add,Complex.exp_eq_one_iff]
    refine ⟨-b,?_⟩
    unfold q
    push_cast
    ring
  refine finsum_congr fun j => ?_
  have adj : D T ((V.L (-1)^j) (V.smul y (l+j) w)) =
      D ((V.L 1^j) T) (V.smul y (l+j) w) := by
    exact other.1 j _ _
  rw [map_smul,map_smul,T_eq_Lneg1,Y_apply_eq_smul,
    show -(-l-1-(j:ℤ))-1 = l+j by ring,adj,skew_sign 0]
  simp only [coeff,smul_eq_mul,div_eq_mul_inv]
  linear_combination (negOnePow b * (-1:ℂ)^j * (j.factorial:ℂ)⁻¹ *
    D ((V.L 1^j) T) (V.smul y (l+j) w)) * sign

#print axioms primary_skew
end MonsterRoute.PowerSectors.Desc
end
