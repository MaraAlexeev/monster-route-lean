import MoonshineCFSG.MoonshineCNGriessSpinDict
import VOA.Moonshine.NondegLattice

/-! # Real coordinates for the finite twisted ground representation

Use exactly the scale already chosen in the Griess dictionary. In those
coordinates the ground form is minus one half times the dot product.
Conjugation gives a negative form on the ground vector alone. This is
the convenient choice on the integral twisted part because every
oscillator monomial there has odd length.

The endpoint `positive` is strict positivity on every nonzero vector of
the actual integral twist for the actual invariant form `TPForm`.
Covariance `barT_charge` here concerns the finite charge operators.
No assertion about covariance for all VOA fields is made in this file.
-/

namespace MonsterRoute.AxisClass.Spin
noncomputable section

open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine
open VOA.Moonshine.AutMonster VOA.Moonshine.GriessDictionary VOA.Moonshine.Nondeg
open VOA.Moonshine.TFormLeech VOA.Moonshine.MonsterGriess VOA.Moonshine.MonsterGriess.Spin
open Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 700000
set_option Elab.async false

abbrev F := SpinIdx → ℂ

theorem scale_ne : spinDictScale ≠ 0 := by
  intro h
  have hs := spinDictScale_sq
  rw [h, zero_pow (by decide)] at hs
  exact (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num)
    spinFormScale_ne_zero))) hs.symm

/-- The same basis and scalar used in the twisted part of the dictionary. -/
def S : F ≃ₗ[ℂ] TLeechT :=
  LinearEquiv.ofBijective (spinDictScale • spinIsoC) (by
    constructor
    · intro x y h
      apply spinIsoC_injective
      exact smul_right_injective TLeechT scale_ne h
    · intro t
      obtain ⟨v, hv⟩ := spinIsoC_surjective (spinDictScale⁻¹ • t)
      exact ⟨v, by rw [LinearMap.smul_apply, hv, smul_inv_smul₀ scale_ne]⟩)

theorem S_apply (v : F) : S v = spinDictScale • spinIsoC v := rfl

theorem scaled_form (v w : F) :
    TForm (S v) (S w) = -(1/2 : ℂ) * (v ⬝ᵥ w) := by
  rw [S_apply, S_apply, LinearMap.map_smul₂, map_smul, smul_eq_mul,
    smul_eq_mul, spinIsoC_apply, spinIsoC_apply, TForm_spinIso]
  rw [← mul_assoc, ← sq, spinDictScale_sq]
  have h := spinFormScale_ne_zero
  field_simp

def barV (v : F) : F := fun i => conj (v i)

/-- Conjugation in the normalized basis, before inserting any oscillator sign. -/
def barT : TLeechT →ₗ⋆[ℂ] TLeechT where
  toFun t := S (barV (S.symm t))
  map_add' x y := by
    rw [map_add, ← map_add S]
    congr 1
    funext i
    simp [barV]
  map_smul' c x := by
    rw [map_smul, ← map_smul S]
    congr 1
    funext i
    simp [barV]

theorem barT_S (v : F) : barT (S v) = S (barV v) := by
  change S (barV (S.symm (S v))) = _
  rw [S.symm_apply_apply]

theorem barT_twice (t : TLeechT) : barT (barT t) = t := by
  obtain ⟨v, rfl⟩ := S.surjective t
  rw [barT_S, barT_S]
  congr 1
  funext i
  simp [barV]

theorem ground_norm (v : F) :
    TForm (barT (S v)) (S v) =
      -(((∑ i, Complex.normSq (v i)) / 2 : ℝ) : ℂ) := by
  rw [barT_S, scaled_form]
  simp only [dotProduct, barV, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum]
  ring

theorem ground_negative {t : TLeechT} (ht : t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ TForm (barT t) t = -(r : ℂ) := by
  obtain ⟨v, rfl⟩ := S.surjective t
  have hv : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact ht (by rw [show v = 0 from funext h, map_zero])
  obtain ⟨i, hi⟩ := hv
  refine ⟨_, div_pos ?_ (by norm_num), ground_norm v⟩
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i,
    Complex.normSq_pos.mpr hi⟩

private theorem fourth_root {z s : ℂ} (h : 1 = z * z * s) (hs : s * s = 1) :
    conj z = s * z := by
  have hz : z ^ 2 = s := by
    rw [sq]
    linear_combination -(s * h) - (z*z) * hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s ^ 2 = (1 : ℂ) ^ 2 by simpa [sq] using hs)
    with rfl | rfl
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z ^ 2 = (1 : ℂ) ^ 2 by simpa using hz)
      with rfl | rfl <;> simp
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z ^ 2 = Complex.I ^ 2 by
      rw [hz, Complex.I_sq]) with rfl | rfl <;> simp

/-! ## The phase in the actual charge matrices -/

def label (α : leech.carrier) := coordOfRed (red leech α)

theorem diagonal (α : leech.carrier) :
    Extraspecial.sgn (signForm (label α) (label α)) = chSign leech α := by
  rw [label, signForm_apply, Extraspecial.sgn_add, pair_coordOfRed_red,
    cocycleExp_coordOfRed, chSign, LatGen.halfNorm, Extraspecial.neg_one_zpow_eq_sgn,
    latticeCocycle_eq_coc, mul_comm]
  rfl

theorem phase_conj (α : leech.carrier) :
    conj (signRefinement (label α)) = chSign leech α * signRefinement (label α) := by
  rw [← diagonal]
  apply fourth_root _ (Extraspecial.sgn_mul_self _)
  have h := signRefinement_add (label α) (label α)
  have hz : label α + label α = 0 := by
    rw [← two_smul (ZMod 2) (label α), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rwa [hz, signRefinement_zero] at h

theorem short_conj (c : ShortIdx) :
    chSign leech (shortVec c) * conj (fullShortSign c) = fullShortSign c := by
  have hp := phase_conj (shortVec c)
  rw [label, coordOfRed_red_shortVec] at hp
  unfold fullShortSign griessShortSign
  rw [map_inv₀, hp, mul_inv]
  have h := chSign_ne_zero leech (shortVec c)
  field_simp

theorem matrix_conj (α : leech.carrier) (i j : SpinIdx) :
    conj (spinOp (label α) i j) = chSign leech α * spinOp (label α) i j := by
  rw [spinOp, Matrix.smul_apply, smul_eq_mul, map_mul, phase_conj,
    qmatR_apply, mul_assoc]
  split
  · rw [sgnR_eq_sgn]
    simp [Extraspecial.sgn]
  · simp

theorem vector_conj (α : leech.carrier) (v : F) :
    barV ((spinOp (label α)).mulVec v) =
      chSign leech α • (spinOp (label α)).mulVec (barV v) := by
  funext i
  simp only [barV, Matrix.mulVec, dotProduct, map_sum, map_mul, matrix_conj,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

abbrev E (α : leech.carrier) := eT leech leech_even leech_isUnit_det_gramMat α

theorem E_scaled (α : leech.carrier) (v : F) :
    E α (S v) = S ((spinOp (label α)).mulVec v) := by
  rw [S_apply, map_smul, S_apply, spinIsoC_apply, spinIsoC_apply]
  exact congrArg (spinDictScale • ·) (spinIso_spinOp α v).symm

theorem barT_charge (α : leech.carrier) (t : TLeechT) :
    barT (E α t) = chSign leech α • E α (barT t) := by
  obtain ⟨v, rfl⟩ := S.surjective t
  rw [E_scaled, barT_S, vector_conj, map_smul, barT_S, E_scaled]

#print axioms scaled_form
#print axioms barT_twice
#print axioms ground_negative
#print axioms short_conj
#print axioms barT_charge

/-! ## The two oscillator signs -/

open MvPolynomial
open scoped TensorProduct

variable {r : ℕ}

private theorem signed_product (a : (ℕ × Fin r) → ℝ) (ha : ∀ v, 0 < a v)
    (d : (ℕ × Fin r) →₀ ℕ) :
    ∃ z : ℝ, 0 < z ∧
      (d.prod fun v m => (-(a v : ℂ)) ^ m * (m.factorial : ℂ)) =
        (-1 : ℂ) ^ d.degree * (z : ℂ) := by
  refine ⟨∏ v ∈ d.support, (a v ^ d v * ((d v).factorial : ℝ)), ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      mul_pos (pow_pos (ha v) _) (by exact_mod_cast Nat.factorial_pos (d v))
  · rw [Finsupp.degree_apply, Finsupp.prod]
    push_cast
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun _ _ => by rw [neg_pow, mul_assoc])

theorem ordinary_weight (d : (ℕ × Fin r) →₀ ℕ) :
    ∃ z : ℝ, 0 < z ∧ uWt d = (-1 : ℂ) ^ d.degree * (z : ℂ) := by
  simpa only [uWt, uVar, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one] using
    signed_product (fun v => (v.1 : ℝ) + 1) (fun _ => by positivity) d

theorem twisted_weight (d : (ℕ × Fin r) →₀ ℕ) :
    ∃ z : ℝ, 0 < z ∧ InvForm.fockWt d = (-1 : ℂ) ^ d.degree * (z : ℂ) := by
  simpa only [InvForm.fockWt, InvForm.cVar, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using
    signed_product (fun v => (v.1 : ℝ) + 1/2) (fun _ => by positivity) d

theorem integral_monomial (d : (ℕ × Fin r) →₀ ℕ) (odd : Odd d.degree)
    {t : TLeechT} (ht : t ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ InvForm.twForm r TForm
      (monomial d 1 ⊗ₜ[ℂ] barT t) (monomial d 1 ⊗ₜ[ℂ] t) = (z : ℂ) := by
  obtain ⟨a, ha, ea⟩ := ground_negative ht
  obtain ⟨b, hb, eb⟩ := twisted_weight d
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  rw [InvForm.twForm_tmul, ea, InvForm.fockForm_monomial_monomial, ite_eq_left rfl,
    eb, odd.neg_one_pow, Complex.ofReal_mul]
  ring

#print axioms ordinary_weight
#print axioms twisted_weight
#print axioms integral_monomial

/-! ## Positivity on the actual integral twisted summand -/

open InvForm VOA.TwistedSector VOA.TwistedHeisenberg

abbrev D := (ℕ × Fin 24) →₀ ℕ

def coeffs : Tw ≃ₗ[ℂ] (D →₀ TLeechT) :=
  TensorProduct.equivFinsuppOfBasisLeft (basisMonomials _ ℂ)

/-- Use the actual dictionary coordinates on the entire twist. Only its
restriction to the integral part is claimed to make the form positive. -/
def barTw : Tw →ₗ⋆[ℂ] Tw :=
  coeffs.symm.toLinearMap.comp ((Finsupp.mapRange.linearMap barT).comp coeffs.toLinearMap)

theorem coeff_bar (d : D) (x : Tw) : tcoeff d (barTw x) = barT (tcoeff d x) := by
  change coeffs (coeffs.symm _) d = _
  rw [coeffs.apply_symm_apply]
  rfl

theorem barTw_twice (x : Tw) : barTw (barTw x) = x := by
  apply sub_eq_zero.mp
  apply eq_zero_of_tcoeff
  intro d
  change coeffs _ d = 0
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero]
  exact (coeff_bar d _).trans (by rw [coeff_bar, barT_twice]; rfl)

theorem coeff_theta (d : D) (x : Tw) :
    tcoeff d (thetaTwLeech x) = -((-1 : ℂ) ^ d.degree • tcoeff d x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, tcoeff_add, hx, hy, tcoeff_add, smul_add, neg_add]
  | tmul p t =>
    rw [thetaTwLeech, twTheta_tmul, tcoeff_tmul, coeff_thetaT, tcoeff_tmul,
      smul_neg, mul_smul]

/-- The parity cut in this model keeps exactly odd oscillator length. -/
theorem integral_iff (x : Tw) :
    x ∈ TP ↔ ∀ d : D, tcoeff d x ≠ 0 → Odd d.degree := by
  have he : x ∈ TP ↔ thetaTwLeech x = x := by
    rw [TP_eq_twFixed, mem_twFixed]
  rw [he]
  constructor
  · intro hx d hd
    by_contra ho
    have ev := Nat.not_odd_iff_even.mp ho
    have h := coeff_theta d x
    rw [hx, ev.neg_one_pow, one_smul] at h
    apply hd
    have hs : (2 : ℂ) • tcoeff d x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
  · intro h
    apply coeffs.injective
    ext d
    change tcoeff d (thetaTwLeech x) = tcoeff d x
    rw [coeff_theta]
    by_cases hd : tcoeff d x = 0
    · simp [hd]
    · simp [(h d hd).neg_one_pow]

def Wbar : TP →ₗ⋆[ℂ] TP :=
  (barTw.comp TP.subtype).codRestrict TP (by
    intro x
    apply (integral_iff _).mpr
    intro d hd
    apply (integral_iff _).mp x.property d
    intro h
    apply hd
    change tcoeff d (barTw x.val) = 0
    rw [coeff_bar, h, map_zero])

theorem Wbar_coe (x : TP) : (Wbar x).val = barTw x.val := by
  unfold Wbar
  rfl

theorem Wbar_twice (x : TP) : Wbar (Wbar x) = x := by
  apply Subtype.ext
  rw [Wbar_coe, Wbar_coe, barTw_twice]

theorem expand (x : Tw) :
    x = ∑ d ∈ (coeffs x).support, monomial d 1 ⊗ₜ[ℂ] tcoeff d x := by
  have h := coeffs.symm_apply_apply x
  unfold coeffs at h
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
  exact h.symm

/-- Every nonzero integral twisted vector has strictly positive real norm. -/
theorem positive (x : TP) (hx : x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ TPForm (Wbar x) x = (z : ℂ) := by
  classical
  let s := (coeffs x.val).support
  have hn : s.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h
    exact hx (Subtype.ext (coeffs.injective (h.trans (map_zero coeffs).symm))))
  have hp : ∀ d ∈ s, ∃ z : ℝ, 0 < z ∧
      fockWt d * TForm (tcoeff d (barTw x.val)) (tcoeff d x.val) = (z : ℂ) := by
    intro d hd
    have h : tcoeff d x.val ≠ 0 := Finsupp.mem_support_iff.mp hd
    have ho := (integral_iff _).mp x.property d h
    obtain ⟨a, ha, ea⟩ := ground_negative h
    obtain ⟨b, hb, eb⟩ := twisted_weight d
    refine ⟨b * a, mul_pos hb ha, ?_⟩
    rw [coeff_bar, ea, eb, ho.neg_one_pow, Complex.ofReal_mul]
    ring
  choose! z hz he using hp
  refine ⟨∑ d ∈ s, z d, Finset.sum_pos hz hn, ?_⟩
  rw [TPForm_apply, Wbar_coe, leechTwForm]
  conv_lhs => rhs; rw [expand x.val]
  rw [map_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun d hd => (twForm_monomial_right _ _ _ _).trans (he d hd)

#print axioms integral_iff
#print axioms Wbar_twice
#print axioms positive

end
end MonsterRoute.AxisClass.Spin
