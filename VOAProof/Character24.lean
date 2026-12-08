import LowCharge
import FiniteQuiet
import VOA.Moonshine.JAnalyticQExpansion
import VOA.Moonshine.Character
import VOA.Modularity.QEvalHolomorphic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-! The character of *any* holomorphic, strongly rational
theory of central charge 24. The proof cancels the simple pole and uses
the weight-zero modular form theorem. It needs no uniqueness conjecture
for the VOA, and no rationality assumption about the Moonshine example. -/
noncomputable section
namespace MonsterRoute.Canonical
open scoped MatrixGroups Manifold ModularForm
open VOA VOA.Moonshine UpperHalfPlane ModularForm Filter Topology
open Thermal

private theorem qne (τ : ℍ) : qFun τ ≠ 0 := Complex.exp_ne_zero _

/-- Read coefficients off by repeatedly taking the limit at the cusp. -/
theorem zero_coeffs (c : ℕ → ℂ)
    (h : ∀ τ : ℍ, HasSum (fun n => c n * qFun τ ^ n) 0) (m : ℕ) : c m = 0 := by
  induction m generalizing c with
  | zero =>
    have t := tendsto_atImInfty_of_hasSum_qExpansion (f := fun _ => (0:ℂ)) (c := c)
      one_pos (fun τ => h τ)
    exact tendsto_nhds_unique t tendsto_const_nhds
  | succ m ih =>
    have t := tendsto_atImInfty_of_hasSum_qExpansion (f := fun _ => (0:ℂ)) (c := c)
      one_pos (fun τ => h τ)
    have z : c 0 = 0 := tendsto_nhds_unique t tendsto_const_nhds
    apply ih (fun n => c (n+1))
    intro τ
    have s := (hasSum_nat_add_iff' 1).mpr (h τ)
    simp only [Finset.range_one,Finset.sum_singleton,z,zero_mul,sub_zero] at s
    have d := s.mul_right (qFun τ)⁻¹
    simpa only [pow_succ,mul_assoc,mul_inv_cancel₀ (qne τ),mul_one,zero_mul] using d

private theorem invariant_constant (f : ℍ → ℂ) (c : ℕ → ℂ)
    (s : ∀ τ : ℍ, HasSum (fun n => c n * qFun τ ^ n) (f τ))
    (md : MDiff f)
    (hs : ∀ τ, f (ModularGroup.S • τ) = f τ)
    (ht : ∀ τ, f (ModularGroup.T • τ) = f τ) : ∀ τ, f τ = c 0 := by
  have inv : ∀ γ : SL(2,ℤ), f ∣[(0:ℤ)] γ = f := by
    apply SlashInvariantForm.slash_action_generators_SL2Z
    · funext τ; simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,hs]
    · funext τ; simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one,ht]
  have b := isBoundedAtImInfty_of_hasSum_qExpansion (f := f) (c := c) one_pos (fun τ => s τ)
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ,e⟩ => e ▸ inv γ
      holo' := md
      bdd_at_cusps' := fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
        (fun γ _ => (inv γ).symm ▸ b) }
  obtain ⟨a,eq⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = Function.const ℍ a at eq
  have t := tendsto_atImInfty_of_hasSum_qExpansion (f := f) (c := c) one_pos (fun τ => s τ)
  rw [eq] at t
  have az : a = c 0 := tendsto_nhds_unique tendsto_const_nhds t
  exact fun τ => (congrFun eq τ).trans az

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

private theorem qeq (τ : ℍ) : VOA.qParam τ = qFun τ := by
  simp [VOA.qParam,qFun,Function.Periodic.qParam]

theorem character_expansion (sr : StronglyRational V) (charge : V.centralCharge = 24) (τ : ℍ) :
    HasSum (fun n : ℕ => (dims V n : ℂ) * qFun τ ^ n) (qFun τ * Z V τ) := by
  let b := 0 - V.centralCharge / 24
  have s : Summable (fun n : ℕ => gradedDim (adjointModule V) (b+n) * VOA.qParam τ ^ n) :=
    qSummable_gradedDim _ _
      (subexponentialCoeffs_adjoint_of_C2Cofinite V sr.toStronglyFinite.vacuum_ne_zero sr.c2Cofinite) τ
  have d (n : ℕ) : gradedDim (adjointModule V) (b+n) = (dims V n : ℂ) := by
    have e : (adjointModule V).weight (0+(n:ℂ)) = V.grading (n:ℤ) := by
      rw [zero_add]
      change adjWeight V (n:ℂ) = _
      simpa using adjWeight_cast V (n:ℤ)
    unfold b
    rw [gradedDim_shift,e]; rfl
  have p : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (τ:ℂ) * b) = (qFun τ)⁻¹ := by
    rw [show b = -1 by unfold b; rw [charge]; norm_num,mul_neg_one,Complex.exp_neg,← qeq]
    rfl
  unfold Z qEvalAt
  change HasSum _ (qFun τ * (Complex.exp (_ * b) * ∑' n : ℕ,
    gradedDim (adjointModule V) (b+n) * VOA.qParam τ ^ n))
  rw [p,mul_inv_cancel_left₀ (qne τ)]
  simpa only [d,qeq] using s.hasSum

private theorem invariantS (sr : StronglyRational V) (hol : Holomorphic V) (τ : ℍ) :
    Z V (ModularGroup.S • τ) = Z V τ := by
  obtain ⟨a,h⟩ := scalar_law V sr hol
  have nz : Z V (imAxis 1 one_pos) ≠ 0 :=
    qEvalAt_gradedDim_ne_zero _ _ (hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
      1 one_pos (Thermal.summable V sr 1 one_pos)
  have t := h (imAxis 1 one_pos)
  rw [reciprocal] at t
  have e : a = 1 := mul_right_cancel₀ nz (t.symm.trans (by simp))
  rw [h,e,one_mul]

private theorem mdZ (sr : StronglyRational V) : MDiff (Z V) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_char_adjoint V sr.toStronglyFinite.vacuum_ne_zero sr.c2Cofinite).congr
    fun w hw => ?_
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,Z]
  exact (qEvalC_coe _ _ (⟨w,hw⟩ : ℍ)).symm

private theorem mdJ : MDiff (fun τ => jInvariant τ - 744) := by
  have e : (fun τ => jInvariant τ - 744) = fun τ => qJ τ * (qFun τ)⁻¹ := by
    funext τ
    unfold qJ
    field_simp [qne τ]
  rw [e]
  exact mdiff_qJ.mul (mdiff_qFun.inv qne)

/-- All charge-24 characters differ from J only in their constant term. -/
theorem charge24_formula (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) :
    (∀ τ, Z V τ - (jInvariant τ - 744) = (dims V 1 : ℂ)) ∧
    (∀ n, (dims V n : ℂ) - PowerSeries.coeff n JShift =
      if n = 1 then (dims V 1 : ℂ) else 0) := by
  let c (n : ℕ) := (dims V n : ℂ) - PowerSeries.coeff n JShift
  let f (τ : ℍ) := Z V τ - (jInvariant τ - 744)
  have z : c 0 = 0 := by
    simp [c,dims,sr.toStronglyFinite.finrank_grading_zero_eq_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have o : c 1 = (dims V 1 : ℂ) := by simp [c,coeff_one_JShift]
  have all (τ : ℍ) : HasSum (fun n => c n * qFun τ ^ n) (qFun τ * f τ) := by
    have t := (character_expansion V sr charge τ).sub (hasSum_JShift τ)
    simpa only [c,f,qFun,sub_mul,mul_sub] using t
  have tailS (τ : ℍ) : HasSum (fun n => c (n+1) * qFun τ ^ n) (f τ) := by
    have t := (hasSum_nat_add_iff' 1).mpr (all τ)
    simp only [Finset.range_one,Finset.sum_singleton,z,zero_mul,sub_zero] at t
    have d := t.mul_right (qFun τ)⁻¹
    rw [mul_comm (qFun τ) (f τ),mul_assoc,mul_inv_cancel₀ (qne τ),mul_one] at d
    simpa only [pow_succ,mul_assoc,mul_inv_cancel₀ (qne τ),mul_one] using d
  have van : ∀ τ, f τ = (dims V 1 : ℂ) := by
    rw [← o]
    apply invariant_constant f (fun n => c (n+1)) tailS ((mdZ V sr).sub mdJ)
    · intro τ; unfold f; rw [invariantS V sr hol,jInvariant_smul]
    · intro τ
      have per : qFun (ModularGroup.T • τ) = qFun τ := by
        rw [UpperHalfPlane.modular_T_smul]
        simp [qFun,Function.Periodic.qParam,UpperHalfPlane.coe_vadd,
          mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I]
      have t := tailS (ModularGroup.T • τ)
      rw [per] at t
      exact t.unique (tailS τ)
  let extra (n : ℕ) : ℂ := if n = 1 then (dims V 1 : ℂ) else 0
  refine ⟨van,fun n => sub_eq_zero.mp (zero_coeffs (fun j => c j - extra j) ?_ n)⟩
  intro τ
  have lone : HasSum (fun n => extra n * qFun τ ^ n) (qFun τ * (dims V 1 : ℂ)) := by
    convert hasSum_ite_eq (1:ℕ) (qFun τ * (dims V 1 : ℂ)) using 1
    funext n
    by_cases e : n = 1 <;> simp [extra,e,mul_comm]
  have t := (all τ).sub lone
  simpa only [sub_mul,van,sub_self] using t

theorem character24 (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (quiet : V.grading 1 = ⊥) :
    (∀ τ, Z V τ = jInvariant τ - 744) ∧
    (∀ n, (dims V n : ℂ) = PowerSeries.coeff n JShift) := by
  have z : dims V 1 = 0 := by
    change Module.finrank ℂ (V.grading 1) = 0
    rw [quiet]; simp
  obtain ⟨a,b⟩ := charge24_formula V sr hol charge
  exact ⟨fun τ => sub_eq_zero.mp (by simpa [z] using a τ),
    fun n => sub_eq_zero.mp (by simpa [z] using b n)⟩

theorem all_weight_two (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) : Module.finrank ℂ (V.grading 2) = 196884 := by
  have t := (charge24_formula V sr hol charge).2 2
  rw [coeff_two_JShift,ite_eq_right (by decide)] at t
  exact_mod_cast sub_eq_zero.mp t

theorem finite_weight_two (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (fin : Finite (Aut V)) :
    Module.finrank ℂ (V.grading 2) = 196884 := by
  have t := (character24 V sr hol charge (finite_quiet_strong V sr fin)).2 2
  rw [coeff_two_JShift] at t
  exact_mod_cast t

theorem moonshine_character (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (quiet : V.grading 1 = ⊥) : MoonshineCharacter V := by
  apply PowerSeries.ext
  intro n
  rw [coeff_charSeries]
  exact (character24 V sr hol charge quiet).2 n

#print axioms charge24_formula
#print axioms all_weight_two
#print axioms moonshine_character
#print axioms character24
#print axioms finite_weight_two
end MonsterRoute.Canonical
