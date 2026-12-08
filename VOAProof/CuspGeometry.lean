import ReadSlope
import Mathlib.NumberTheory.ModularForms.QExpansion
import PoleWeight
import VOA.Moonshine.MoonshineCNRationalTraces

/-! Evaluate the normalized Laurent series anywhere on the upper
half-plane. A horizontal translation rotates each coefficient. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

open scoped Real UpperHalfPlane Manifold
open Function UpperHalfPlane

def laurent (a : disk 1) (τ : ℍ) :=
  analyticValue a (Periodic.qParam 1 τ) / Periodic.qParam 1 τ

theorem axis_param {x : ℝ} (hx : 0 < x) {w : ℝ} (hw : 0 < w) :
    Periodic.qParam w (upper x hx) = nome 1 (x/w) := by
  change Complex.exp (2*π*Complex.I*point x/w) = _
  rw [nome,Nat.cast_one,div_one,Complex.ofReal_exp]
  push_cast
  congr 1
  unfold point
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have n : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  linear_combination (x:ℂ)*Complex.I_sq

theorem axis_value (a : disk 1) {x : ℝ} (hx : 0 < x) :
    analyticValue a (nome 1 x) = nome 1 x * laurent a (upper x hx) := by
  rw [laurent,axis_param hx one_pos,div_one,mul_div_cancel₀ _ (nome_ne _ _)]

theorem circle_sum (a : disk 1) {z : ℂ} {x : ℝ} (hx : 0 < x) (eq : ‖z‖ = Real.exp (-x)) :
    Summable (fun n => coeff n a.val * z^n) := by
  refine Summable.of_norm_bounded (HasSum.summable (at_reads hx a)).norm (fun n => ?_)
  simp [norm_pow,eq,nome,Complex.norm_exp]

theorem shifted_series (a : disk 1) (nz : constantCoeff a.val ≠ 0)
    {η : ℂ} (unit : ‖η‖ = 1) :
    ∃ f : disk 1, constantCoeff f.val ≠ 0 ∧ ∀ x : ℝ, 0 < x →
      analyticValue f (nome 1 x) = η⁻¹ * analyticValue a (η * nome 1 x) := by
  let b := PowerSeries.mk (fun n => η⁻¹ * coeff n a.val * η^n)
  have sum (x : ℝ) (hx : 0 < x) : reads (nome 1 x) b
      (η⁻¹ * analyticValue a (η * nome 1 x)) := by
    have h := circle_sum a (z := η * nome 1 x) hx (by simp [unit,nome,Complex.norm_exp])
    refine (h.hasSum.mul_left _).congr_fun (fun n => ?_)
    unfold b
    rw [coeff_mk,mul_pow]
    ring
  let f : disk 1 := ⟨b,fun x hx => ⟨_,sum x hx⟩⟩
  have ne : η ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  refine ⟨f,?_,fun x hx => (value_eq f hx).trans (HasSum.unique (at_reads hx f) (sum x hx))⟩
  change constantCoeff b ≠ 0
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [b,ne,nz]

theorem affine_param {r b x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    Periodic.qParam 1 ((r:ℂ)*point x+b) = Complex.exp (2*π*Complex.I*b)*nome 1 (r*x) := by
  rw [Periodic.qParam,Complex.ofReal_one,div_one,mul_add,Complex.exp_add,mul_comm]
  congr 1
  have h := axis_param (mul_pos hr hx) one_pos
  rw [div_one] at h
  rw [← h,Periodic.qParam,Complex.ofReal_one,div_one]
  change Complex.exp (_ * _) = Complex.exp (_ * point (r*x))
  rw [show (r:ℂ)*point x = point (r*x) by unfold point; push_cast; ring]

end MonsterRoute.Heat.Twining
end

/-! Recognize the two expansions geometrically. A symmetry taking
zero to infinity gives a pole. A nonzero value at the other kind
of cusp gives a series with nonzero constant term. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

open scoped Real UpperHalfPlane Manifold
open Function UpperHalfPlane

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

theorem pole_expansion_at (a : disk 1) (nz : constantCoeff a.val ≠ 0)
    (γ : GL (Fin 2) ℝ) (det : 0 < γ.det.val) (zero : γ 1 1 = 0)
    (symm : ∀ τ, laurent a (γ • τ) = laurent a τ) :
    ∃ f : disk 1, ∃ r : ℝ, r = γ.det.val / (γ 1 0)^2 ∧ expansion a f r r := by
  have d := det
  rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,zero,mul_zero] at d
  have c : γ 1 0 ≠ 0 := by intro h; simp [h] at d
  let r := -(γ 0 1 * γ 1 0)/(γ 1 0)^2
  let b := γ 0 0 / γ 1 0
  have hr : 0 < r := div_pos (by linarith) (sq_pos_of_ne_zero c)
  let η := Complex.exp (2*π*Complex.I*b)
  have unit : ‖η‖ = 1 := by simp [η,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  obtain ⟨f,n,h⟩ := shifted_series a nz unit
  have eq : r = γ.det.val / (γ 1 0)^2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,zero,mul_zero,zero_sub]
  refine ⟨f,r,eq,hr,n,?_⟩
  intro x hx
  have p := dual_points hx
  have t : ((γ • upper x hx : ℍ):ℂ) = (r:ℂ)*point (dual x)+b := by
    rw [coe_smul_of_det_pos det,num,denom,zero]
    change ((γ 0 0:ℂ)*point x+γ 0 1)/((γ 1 0:ℂ)*point x+((0:ℝ):ℂ)) = _
    unfold r b
    push_cast
    have cc := Complex.ofReal_ne_zero.mpr c
    have xx : point x ≠ 0 := by intro e; rw [e,zero_mul] at p; norm_num at p
    field_simp
    linear_combination ((γ 0 1:ℂ)*(γ 1 0:ℂ))*p
  rw [axis_value a hx,← symm,laurent,t,affine_param hr (dual_pos hx),h _ (mul_pos hr (dual_pos hx))]
  simp only [nome,Nat.cast_one,div_one,Real.exp_neg,Complex.ofReal_inv,η]
  have e := Complex.ofReal_ne_zero.mpr (Real.exp_pos (r*dual x)).ne'
  field_simp

theorem pole_expansion (a : disk 1) (nz : constantCoeff a.val ≠ 0)
    (γ : GL (Fin 2) ℝ) (det : 0 < γ.det.val) (zero : γ 1 1 = 0)
    (symm : ∀ τ, laurent a (γ • τ) = laurent a τ) :
    ∃ f : disk 1, ∃ r : ℝ, expansion a f r r := by
  obtain ⟨f,r,_,h⟩ := pole_expansion_at a nz γ det zero symm
  exact ⟨f,r,h⟩

def at_zero (a : disk 1) (τ : ℍ) := laurent a (ModularGroup.S • τ)

theorem regular_expansion (a : disk 1) {w : ℝ} (hw : 0 < w)
    (per : Periodic (at_zero a ∘ ofComplex) w)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (at_zero a))
    (bounded : IsBoundedAtImInfty (at_zero a)) (nz : valueAtInfty (at_zero a) ≠ 0) :
    ∃ f : disk 1, expansion a f 0 (1/w) := by
  let v := qExpansion w (at_zero a)
  have read (y : ℝ) (hy : 0 < y) : reads (nome 1 (y/w)) v (at_zero a (upper y hy)) := by
    have h := hasSum_qExpansion hw per hol bounded (upper y hy)
    simpa only [smul_eq_mul,axis_param hy hw] using! h
  let f : disk 1 := ⟨v,fun x hx => ⟨_,by
    simpa only [mul_div_cancel_right₀ _ hw.ne'] using read (x*w) (mul_pos hx hw)⟩⟩
  refine ⟨f,one_div_pos.mpr hw,?_,?_⟩
  · change constantCoeff v ≠ 0
    rw [← coeff_zero_eq_constantCoeff_apply,qExpansion_coeff_zero hw
      (analyticAt_cuspFunction_zero hw per hol bounded) per]
    exact nz
  intro x hx
  have eq : ModularGroup.S • upper (dual x) (dual_pos hx) = upper x hx := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    change (-point (dual x))⁻¹ = point x
    exact inv_eq_of_mul_eq_one_right (by rw [neg_mul,mul_comm,dual_points hx,neg_neg])
  rw [zero_mul,Real.exp_zero,Complex.ofReal_one,mul_one,one_div,inv_mul_eq_div,
    value_eq f (div_pos (dual_pos hx) hw),axis_value a hx]
  have h := HasSum.unique (at_reads (div_pos (dual_pos hx) hw) f) (read _ (dual_pos hx))
  rw [at_zero,eq] at h
  rw [show evaluate 1 _ f = _ from h]

#print axioms pole_expansion
#print axioms regular_expansion
end MonsterRoute.Heat.Twining
end

/-! Genus zero leaves just one possible obstruction at the cusp
zero. The ordinary function could tend to zero there. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

open scoped Real UpperHalfPlane Manifold
open Function UpperHalfPlane

open VOA.Moonshine VOA.Moonshine.ConwayNorton Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Modular

theorem alternatives (a : disk 1) (nz : constantCoeff a.val ≠ 0)
    {Γ : Subgroup (GL (Fin 2) ℝ)} {M : ℕ} (pos : 0 < M) (det : Γ.HasDetOne)
    (inc : gamma1GL M ≤ Γ) (comm : Subgroup.Commensurable Γ 𝒮ℒ)
    (H : IsNormalizedHauptmodul Γ (laurent a))
    (no : (¬ Tendsto (at_zero a) atImInfty (𝓝 0)) ∨ ∃ τ, laurent a τ = 0) :
    ∃ (f : disk 1) (r : ℝ), expansion a f 0 r ∨ expansion a f r r := by
  let δ := mapGL ℝ ModularGroup.S
  let c := δ • cuspInfty
  have dp : 0 < δ.det.val := by rw [show δ.det.val = 1 from det_val_mapGL _]; exact one_pos
  by_cases e : ∃ γ ∈ Γ, γ • cuspInfty = c
  · obtain ⟨γ,h,t⟩ := e
    have inv := Γ.inv_mem h
    have d : 0 < (γ⁻¹).det.val := by rw [det.det_eq inv]; exact one_pos
    have eq : (γ⁻¹ * δ) • cuspInfty = cuspInfty := by
      rw [mul_smul,show δ • cuspInfty = γ • cuspInfty from t.symm,inv_smul_smul]
    have z := OnePoint.smul_infty_eq_self_iff.mp eq
    have zero : (γ⁻¹) 1 1 = 0 := by
      have a : δ 0 0 = 0 := by change ((0:ℤ):ℝ) = 0; norm_num
      have b : δ 1 0 = 1 := by change ((1:ℤ):ℝ) = 1; norm_num
      change ((γ⁻¹).val * δ.val) 1 0 = 0 at z
      rw [Matrix.mul_apply,Fin.sum_univ_two,a,b,mul_zero,zero_add,mul_one] at z
      exact z
    obtain ⟨f,r,w⟩ := pole_expansion a nz _ d zero (H.invariant _ inv)
    exact ⟨f,r,Or.inr w⟩
  have other : IsOtherCusp Γ c :=
    ⟨comm.isCusp_iff.mpr (isCusp_SL2Z_iff'.mpr ⟨ModularGroup.S,rfl⟩),
      fun γ h eq => e ⟨γ,h,eq⟩⟩
  obtain ⟨v,hv⟩ := H.cuspFinite c other
  have lim : Tendsto (at_zero a) atImInfty (𝓝 v) := hv δ ⟨dp,rfl⟩
  have val : valueAtInfty (at_zero a) ≠ 0 := by
    rw [valueAtInfty,lim.limUnder_eq]
    intro eq
    rcases no with no|⟨τ,z⟩
    · exact no (eq ▸ lim)
    exact H.cuspValue_not_attained c v other hv τ (z.trans eq.symm)
  have per := periodic_comp_smul_ofComplex (f := laurent a) (δ := δ) (h := M)
    (H.invariant _ (conj_glUpperUnipotent_mem_of_gamma1GL_le inc ModularGroup.S))
  obtain ⟨f,w⟩ := regular_expansion a (Nat.cast_pos.mpr pos) per
    (H.holomorphic.comp (mdifferentiable_smul dp)) (lim.isBigO_one ℝ) val
  exact ⟨f,_,Or.inl w⟩

#print axioms alternatives
end MonsterRoute.Heat.Twining
end
