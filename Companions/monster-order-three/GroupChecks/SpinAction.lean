import SpinCompact
import AxisClass

/-! # Compact conjugation and the mixed twisted action

The oscillator creation exponential has real coefficients by Newton recursion.
The annihilation part then follows by commuting one creation variable at a time.
Together with the ground phase this gives the exact charge action on the twist.
-/

namespace MonsterRoute.AxisClass.Spin
noncomputable section

open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine
open VOA.Moonshine.GriessDictionary VOA.Moonshine.Nondeg VOA.Moonshine.TFormLeech
open VOA.Moonshine.InvForm VOA.Moonshine.LatticeTwisted VOA.Moonshine.SigmaTop
open VOA.Moonshine.MonsterGriess VOA.Moonshine.MonsterGriess.Spin
open VOA.TwistedHeisenberg MvPolynomial
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 650000
set_option Elab.async false

variable {r : ℕ}

abbrev starP (p : FockT r) := MvPolynomial.map (starRingEnd ℂ) p

theorem starP_smul (c : ℂ) (p : FockT r) : starP (c • p) = conj c • starP p := by
  simp only [starP, smul_eq_C_mul, map_mul, map_C]

theorem starP_vVar (v : Fin r → ℂ) (hv : ∀ i, conj (v i) = v i) (n : ℕ) :
    starP (vVarT v n) = vVarT v n := by
  unfold vVarT starP
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← starP, starP_smul, hv, starP, map_X]

theorem starP_dM (v : Fin r → ℂ) (hv : ∀ i, conj (v i) = v i) (k : ℕ) :
    starP (dM v k) = dM v k := by
  unfold dM
  split
  · rw [starP_smul, map_ofNat, starP_vVar v hv]
  · exact map_zero _

theorem starP_exp (v : Fin r → ℂ) (hv : ∀ i, conj (v i) = v i) (p : ℕ) :
    starP (nexp (dM v) p) = nexp (dM v) p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    cases p with
    | zero => rw [nexp_zero]; exact map_one _
    | succ p =>
      rw [nexp_succ, starP_smul, map_inv₀, map_add, map_natCast, map_one, starP, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      exact congrArg₂ (· * ·) (starP_dM v hv _) (ih (p-k) (by omega))

theorem starP_DD (v : Fin r → ℂ) (hv : ∀ i, conj (v i) = v i)
    (a : ℤ) (p : FockT r) :
    starP (DD v a p) = DD v a (starP p) := by
  induction p using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [show (C c : FockT r) = c • (1 : FockT r) by rw [smul_eq_C_mul, mul_one],
      map_smul, starP_smul, starP_smul, show starP (1 : FockT r) = 1 from map_one _,
      map_smul, InvForm.DD_one]
    congr 1
    unfold sMz
    split
    · exact starP_exp v hv _
    · exact map_zero _
  | add p q hp hq =>
    rw [map_add, starP, map_add, starP, map_add, map_add]
    exact congrArg₂ (· + ·) (hp a) (hq a)
  | mul_X p x hp =>
    rw [mul_comm p, DD_X_mul, starP, map_sub, map_mul, starP, map_mul, map_X, DD_X_mul]
    exact congrArg₂ (· - ·) (congrArg (X x * ·) (hp a))
      (by rw [← starP, starP_smul, hv, hp])

theorem barTw_tmul (p : FockT 24) (t : TLeechT) :
    barTw (p ⊗ₜ[ℂ] t) = starP p ⊗ₜ[ℂ] barT t := by
  apply coeffs.injective
  ext d
  change tcoeff d _ = tcoeff d _
  rw [coeff_bar, tcoeff_tmul, tcoeff_tmul, starP, coeff_map, map_smulₛₗ]

theorem cast_charge {r : ℕ} (h : rank leech = r) (α : leech.carrier) (k : ℤ)
    (p : FockT r) (t : TLeechT) :
    (h ▸ latticeTwistedModule leech leech_even leech_isUnit_det_gramMat leech_posDef :
      TwistedModule (thetaAut leech leech_even leech_posDef) 2 (FockT r ⊗[ℂ] TLeechT)).YM
        (latChargeGen leech α) k (p ⊗ₜ t) =
    (2 : ℂ) ^ (-(leech.form α α)) •
      (DD (fun i => chargeCoord leech α (Fin.cast h.symm i)) (-k - 2 + leech.form α α) p
        ⊗ₜ E α t) := by
  subst h
  simp only [Fin.cast_eq_self, latticeTwistedModule_YM]
  change YML _ _ _ (echg leech α) k _ = _
  rw [YML_echg leech leech_even leech_isUnit_det_gramMat leech_posDef]
  exact YTg_tmul _ _ _ _ _ _ _

theorem barTw_echg (α : leech.carrier) (k : ℤ) (x : Tw) :
    barTw (leechTwistedModule.YM (latChargeGen leech α) k x) =
      chSign leech α • leechTwistedModule.YM (latChargeGen leech α) k (barTw x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | tmul p t =>
    have h (p : FockT 24) (t : TLeechT) :
        leechTwistedModule.YM (latChargeGen leech α) k (p ⊗ₜ t) = _ :=
      cast_charge leech_rank α k p t
    rw [h, map_smulₛₗ, barTw_tmul, barTw_tmul, h, map_zpow₀, map_ofNat,
      starP_DD _ (fun i => by simp [chargeCoord]), barT_charge, TensorProduct.tmul_smul,
      smul_comm]

theorem Wbar_frame (α : leech.carrier) (n : ℤ) (x : TP) :
    Wbar (mode (plusModule.YM (frameX0P α)) n x) =
      chSign leech α • mode (plusModule.YM (frameX0P α)) n (Wbar x) := by
  apply Subtype.ext
  rw [Wbar_coe, Submodule.coe_smul, mode_plusModule, mode_plusModule, Wbar_coe]
  change barTw (leechTwistedModule.YM (frameX0 α) _ _) =
    _ • leechTwistedModule.YM (frameX0 α) _ _
  rw [frameX0, map_add, Pi.add_apply, LinearMap.add_apply, map_add, barTw_echg,
    barTw_echg, chSign_neg, LinearMap.add_apply, smul_add]

theorem starP_hvec (i : Fin 24) : starP (hvec (conwayVec i)) = hvec (conwayVec i) := by
  unfold hvec starP
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← starP, starP_smul, starP, map_X]
  simp [conwayVec, chargeCoord]

theorem Wbar_dictionary (N : SpaceW) : Wbar (spinDict N) = spinDict N := by
  rw [spinDict_apply, spinTopVec_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v : F := fun s => spinToConway N s i
  have hv : barV v = v := by
    funext s
    simp [barV, v, spinToConway_apply]
  apply Subtype.ext
  rw [Wbar_coe, Submodule.coe_smul, spinTopState_apply, hP_coe, ← TensorProduct.tmul_smul]
  change barTw (hvec (conwayVec i) ⊗ₜ S v) = hvec (conwayVec i) ⊗ₜ S v
  rw [barTw_tmul, starP_hvec, barT_S, hv]

#print axioms starP_DD
#print axioms barTw_echg
#print axioms Wbar_frame
#print axioms Wbar_dictionary

end
end MonsterRoute.AxisClass.Spin

namespace MonsterRoute.AxisClass.Spin
noncomputable section

open VOA VOA.Moonshine VOA.Moonshine.Nondeg VOA.IntegralLattice
open VOA.SkewIntertwiner
open scoped ComplexConjugate

set_option maxHeartbeats 700000
set_option Elab.async false

section General
variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    {A : VertexOperatorAlgebra V}

theorem anti_sum {ι : Type*} (J : M →ₗ⋆[ℂ] M) (h : Function.Injective J) (f : ι → M) :
    J (∑ᶠ i, f i) = ∑ᶠ i, J (f i) :=
  J.toAddMonoidHom.map_finsum_of_injective h _

theorem real_sign (i : ℤ) : conj (negOnePow i) = negOnePow i := by
  unfold negOnePow
  split <;> simp

theorem real_binomial (i j : ℤ) : conj (cbz i j) = cbz i j := by
  unfold cbz
  split <;> simp [gBinom]

variable (B : WeakModule A M) (I : V →ₗ⋆[ℂ] V) (J : M →ₗ⋆[ℂ] M)

theorem act_scale (a : V) (c : ℂ) (n : ℤ) (x : M) :
    B.act (c • a) n x = c • B.act a n x := by
  rw [WeakModule.act_def, WeakModule.act_def, map_smul, mode_smul, LinearMap.smul_apply]

/-- Covariance on one input state, tested at all modes and on all target vectors. -/
def respects : Submodule ℂ V where
  carrier := {a | ∀ n v, J (B.act a n v) = B.act (I a) n (J v)}
  zero_mem' := by simp [WeakModule.act_def]
  add_mem' := by
    intro a b ha hb n v
    rw [WeakModule.act_add_left, map_add J, map_add I, WeakModule.act_add_left, ha, hb]
  smul_mem' := by
    intro c a ha n v
    have h := ha n v
    simp only [WeakModule.act_def] at h ⊢
    rw [map_smul, mode_smul, LinearMap.smul_apply, map_smulₛₗ J, h, map_smulₛₗ I,
      map_smul, mode_smul, LinearMap.smul_apply]

theorem resp_vac (hv : I A.vacuum = A.vacuum) : A.vacuum ∈ respects B I J := by
  intro n v
  rw [hv, WeakModule.act_vacuum, WeakModule.act_vacuum]
  split <;> simp

theorem resp_product (inj : Function.Injective J) {a b : V}
    (ha : a ∈ respects B I J) (hb : b ∈ respects B I J)
    (m : ℤ) (h : I (A.smul a m b) = A.smul (I a) m (I b)) :
    A.smul a m b ∈ respects B I J := by
  intro n v
  change ∀ k y, J (mode (B.YM a) k y) = mode (B.YM (I a)) k (J y) at ha
  change ∀ k y, J (mode (B.YM b) k y) = mode (B.YM (I b)) k (J y) at hb
  rw [h, WeakModule.act_def, WeakModule.act_def, module_iterate0, module_iterate0,
    anti_sum J inj]
  refine finsum_congr fun i => ?_
  rw [map_smulₛₗ, map_mul, real_sign, real_binomial, map_sub, map_smulₛₗ,
    real_sign, ha, hb, hb, ha]

theorem resp_skew (inj : Function.Injective J) (hom : ∀ a, a ∈ respects B I J)
    (hc : I A.conformalVector = A.conformalVector) (t : M) (n : ℤ) (u : V) :
    J (wMode B t n u) = wMode B (J t) n (I u) := by
  have hh (a : V) (k : ℤ) (y : M) : J (B.act a k y) = B.act (I a) k (J y) := hom a k y
  have h (y : M) : J (Lm1 B y) = Lm1 B (J y) := by
    have e := hh A.conformalVector 0 y
    rw [hc] at e
    exact e
  have hp (i : ℕ) (y : M) : J ((Lm1 B ^ i) y) = (Lm1 B ^ i) (J y) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Module.End.mul_apply, h, ih, Module.End.mul_apply]
  rw [wMode, wMode, anti_sum J inj]
  refine finsum_congr fun i => ?_
  rw [wTerm, wTerm, map_smulₛₗ, map_mul, real_sign, map_inv₀, map_natCast, hp, hh]

end General

/-- The ordinary input facts needed from lattice conjugation. -/
structure LatticeBar where
  J : VPlus →ₗ⋆[ℂ] VPlus
  twice : ∀ x, J (J x) = x
  vacuum : J leechVOAPlus.vacuum = leechVOAPlus.vacuum
  conformal : J leechVOAPlus.conformalVector = leechVOAPlus.conformalVector
  charge : ∀ α, J (frameX0P α) = chSign leech α • frameX0P α
  action : ∀ α n x, J (leechVOAPlus.smul (frameX0P α) n x) =
    leechVOAPlus.smul (J (frameX0P α)) n (J x)

namespace LatticeBar

variable (P : LatticeBar)

theorem Jin : Function.Injective P.J := Function.LeftInverse.injective P.twice

theorem all_respect :
    (respects (adjointModule leechVOAPlus).toWeakModule P.J P.J ⊓
      respects plusModule.toWeakModule P.J Wbar : Submodule ℂ VPlus) = ⊤ := by
  have wi : Function.Injective Wbar := Function.LeftInverse.injective Wbar_twice
  apply leechPlus_generated
  · exact ⟨resp_vac _ _ _ P.vacuum, resp_vac _ _ _ P.vacuum⟩
  · intro a ha b hb n
    have he : P.J (leechVOAPlus.smul a n b) = leechVOAPlus.smul (P.J a) n (P.J b) :=
      ha.1 n b
    exact ⟨resp_product _ _ _ P.Jin ha.1 hb.1 n he, resp_product _ _ _ wi ha.2 hb.2 n he⟩
  · intro α
    refine ⟨P.action α, ?_⟩
    intro n x
    rw [P.charge, act_scale]
    exact Wbar_frame α n x

theorem ordinary (u : VPlus) (n : ℤ) (v : VPlus) :
    P.J (leechVOAPlus.smul u n v) = leechVOAPlus.smul (P.J u) n (P.J v) := by
  have h := congrArg (fun S : Submodule ℂ VPlus => u ∈ S) P.all_respect
  exact (Eq.mpr h Submodule.mem_top).1 n v

theorem mixed (u : VPlus) : u ∈ respects plusModule.toWeakModule P.J Wbar := by
  have h := congrArg (fun S : Submodule ℂ VPlus => u ∈ S) P.all_respect
  exact (Eq.mpr h Submodule.mem_top).2

theorem skew (t : TP) (n : ℤ) (u : VPlus) :
    Wbar (wMode plusModule.toWeakModule t n u) =
      wMode plusModule.toWeakModule (Wbar t) n (P.J u) :=
  by
    have wi : Function.Injective Wbar := Function.LeftInverse.injective Wbar_twice
    exact resp_skew plusModule.toWeakModule P.J Wbar wi P.mixed P.conformal t n u

end LatticeBar

#print axioms LatticeBar.ordinary
#print axioms LatticeBar.mixed
#print axioms LatticeBar.skew

end
end MonsterRoute.AxisClass.Spin
