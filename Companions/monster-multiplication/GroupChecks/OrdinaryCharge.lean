import OrdinaryBar
noncomputable section
namespace MonsterRoute.AxisClass.Spin
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine VOA.Moonshine.Nondeg
open VOA.Moonshine.InvForm HeisenbergN MvPolynomial
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {r : ℕ}

theorem polyBar_grade {k : ℤ} {p : FockN r} (h : p ∈ gradingZN r k) :
    polyBar r p ∈ gradingZN r k := by
  rw [gradingZN] at h ⊢
  split at h
  · rename_i pos
    rw [if_pos pos]
    intro d hd
    exact h (fun e => hd (by rw [polyBar_coeff,e,map_zero]))
  · rename_i neg
    rw [if_neg neg]
    rw [Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _

variable (L : VOA.IntegralLattice.{0})
theorem latBar_grade {k : ℤ} {x : LC L} (h : x ∈ gradingLatGen L k) :
    latBar L x ∈ gradingLatGen L k := by
  rw [gradingLatGen] at h
  refine Submodule.iSup_induction _ (motive := fun x => latBar L x ∈ gradingLatGen L k)
    h (fun a y hy => ?_) (by simp) (fun u v hu hv => ?_)
  · obtain ⟨p,hp,rfl⟩ := hy
    rw [mkEα_apply,← latStateGen,latBar_state]
    refine Submodule.smul_mem _ _ ((le_iSup (fun b =>
      bigradα L (k-LatGen.halfNorm L b,b)) a) ?_)
    exact ⟨_,polyBar_grade hp,rfl⟩
  · rw [map_add]
    exact Submodule.add_mem _ hu hv

theorem Ubar_grade {k : ℤ} {x : VPlus} (h : x ∈ leechVOAPlus.grading k) :
    Ubar x ∈ leechVOAPlus.grading k :=
  latBar_grade leech (x:=x.val) (k:=k) h

theorem Ubar_vacuum : Ubar leechVOAPlus.vacuum = leechVOAPlus.vacuum := by
  apply Subtype.ext
  change latBar leech (latVacuumGen leech) = _
  rw [latVacuumGen,latBar_state,chSign_zero,one_smul,vacuumN,polyBar_one]
  rfl

theorem polyBar_omega {r : ℕ} : polyBar r (ωN r 1) = ωN r 1 := by
  rw [ωN,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ωNa,oscN_apply_neg _ _ _ (by decide : (-1:ℤ)<0),
    oscN_apply_neg _ _ _ (by decide : (-1:ℤ)<0),vacuumN,map_smulₛₗ]
  simp only [polyBar_mul,polyBar_X,polyBar_one,map_div₀,map_one,map_mul,map_ofNat]

theorem Ubar_conformal :
    Ubar leechVOAPlus.conformalVector = leechVOAPlus.conformalVector := by
  apply Subtype.ext
  change latBar leech (omegaLatGen leech) = omegaLatGen leech
  rw [omegaLatGen,mkEα_apply,← latStateGen,latBar_state,chSign_zero,one_smul,polyBar_omega]

theorem charge_real (a : L.carrier) (b : Fin (rank L)) :
    conj (chargeCoord L a b) = chargeCoord L a b := Complex.conj_ofReal _

theorem polyBar_var (a : L.carrier) (m : ℕ) :
    polyBar _ (vVar L a m) = vVar L a m := by
  rw [vVar,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smulₛₗ,charge_real,polyBar_X]

theorem polyBar_schur (a : L.carrier) (k : ℕ) :
    polyBar _ (vSchur L a k) = vSchur L a k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [vSchur_zero,polyBar_one]
    | succ n =>
      rw [vSchur_succ,map_smulₛₗ,map_sum,map_inv₀,map_add,map_natCast,map_one]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by
        rw [polyBar_mul,polyBar_var,ih (n-m) (by omega)]

theorem EEVec_X (a : L.carrier) (t : ℤ) (p : FockN (rank L))
    (m : ℕ) (b : Fin (rank L)) :
    EEVec L a t (p * X (m,b)) =
      (EEVec L a t p) * X (m,b) - chargeCoord L a b • EEVec L a (t - -((m:ℤ)+1)) p := by
  rw [X_mul_eq_oscN,X_mul_eq_oscN,oscN_EEVec_apply L b a (by omega),add_sub_cancel_right]

theorem polyBar_EEVec (a : L.carrier) (t : ℤ) (p : FockN (rank L)) :
    polyBar _ (EEVec L a t p) = EEVec L a t (polyBar _ p) := by
  induction p using MvPolynomial.induction_on generalizing t with
  | C c =>
    rw [show (MvPolynomial.C c : FockN (rank L)) = c • vacuumN (rank L) by
      rw [vacuumN,smul_eq_C_mul,mul_one],map_smul,map_smulₛₗ,map_smulₛₗ,map_smul]
    have h : polyBar (rank L) (vacuumN (rank L)) = vacuumN (rank L) := polyBar_one
    rw [h,EEVec_vacuum]
    split
    · rw [polyBar_schur]
    rw [map_zero]
  | add p q h k => rw [map_add,map_add,map_add,map_add,h,k]
  | mul_X p i ih =>
    obtain ⟨m,b⟩ := i
    rw [EEVec_X,map_sub,polyBar_mul,polyBar_X,map_smulₛₗ,charge_real,
      polyBar_mul,polyBar_X,EEVec_X,ih,ih]

theorem latBar_charge (a : L.carrier) :
    latBar L (latChargeGen L a) = chSign L a • latChargeGen L a := by
  rw [latChargeGen,latBar_state,vacuumN,polyBar_one]

theorem latBar_Y (ev : L.Even) (a : L.carrier) (t : ℤ) (x : LC L) :
    latBar L (Yeαvec L a t x) = chSign L a • Yeαvec L a t (latBar L x) := by
  induction x using induction_latState L with
  | h0 => simp
  | hadd x y h k => rw [map_add,map_add,h,k,map_add,map_add,smul_add]
  | hsmul c x h => rw [map_smul,map_smulₛₗ,h,map_smulₛₗ,map_smul,smul_comm]
  | hst p b =>
    rw [Yeαvec_tmul,map_smulₛₗ,cocycle_real,latBar_state,polyBar_EEVec,
      chSign_add L ev,latBar_state,map_smul,Yeαvec_tmul]
    simp only [smul_smul]
    congr 1
    ring

theorem Ubar_frameX0 (a : leech.carrier) :
    Ubar (frameX0P a) = chSign leech a • frameX0P a := by
  apply Subtype.ext
  change latBar leech (frameX0 a) = chSign leech a • frameX0 a
  rw [frameX0,map_add,latBar_charge,latBar_charge,chSign_neg,smul_add]

theorem Ubar_action (a : leech.carrier) (k : ℤ) (x : VPlus) :
    Ubar (leechVOAPlus.smul (frameX0P a) k x) =
      leechVOAPlus.smul (Ubar (frameX0P a)) k (Ubar x) := by
  rw [Ubar_frameX0,PreVertexAlgebra.smul_smul_left]
  apply Subtype.ext
  change latBar leech ((mode ((adjointModule leechVOAPlus).YM (frameX0P a)) k x).val) =
    chSign leech a • (mode ((adjointModule leechVOAPlus).YM (frameX0P a)) k (Ubar x)).val
  rw [coe_mode_frameX0P,coe_mode_frameX0P,Ubar_coe,map_add]
  unfold mode
  rw [latBar_Y leech leech_even,latBar_Y leech leech_even,chSign_neg,smul_add]

#print axioms Ubar_grade
#print axioms Ubar_vacuum
#print axioms Ubar_conformal
#print axioms polyBar_EEVec
#print axioms Ubar_frameX0
#print axioms Ubar_action
end MonsterRoute.AxisClass.Spin
