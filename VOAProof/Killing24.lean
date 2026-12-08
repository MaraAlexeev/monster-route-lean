import QuadraticCurrent
import Mathlib.Algebra.Lie.CartanCriterion

/-! The Dong–Mason trace identity in central charge 24. The Killing form
is the current pairing times (dim V₁ - 24)/12. Hence only dimension 24
can occur in the nonzero, nonsemisimple branch. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Classification.COne.DMCOne Module

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem pairing_exists (sr : StronglyRational V) :
    ∃ p : LinearMap.BilinForm ℂ (V.grading 1),
      (∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum) ∧
      (∀ u x, p u x = p x u) ∧
      (∀ u, u ≠ 0 → ∃ x, p u x ≠ 0) := by
  obtain ⟨B,full,rad⟩ := sr.selfDual
  have nz := sr.toStronglyFinite.vacuum_ne_zero
  let a := B.form V.vacuum V.vacuum
  have an : a ≠ 0 := form_vacuum_ne_zero_of_leftRadical_eq_bot nz rad
  let D := InvariantForm.scale a⁻¹ B
  have normal : D.Normalized := by
    rw [InvariantForm.Normalized,InvariantForm.NormalizedAt,InvariantForm.scale_form_apply,
      smul_eq_mul,inv_mul_cancel₀ an]
  let p : LinearMap.BilinForm ℂ (V.grading 1) :=
    -(D.form.compl₁₂ (V.grading 1).subtype (V.grading 1).subtype)
  have law (u x : V.grading 1) : V.smul u 1 x = p u x • V.vacuum :=
    InvariantForm.eval_oneMode_grading1 (full.scale a⁻¹) normal u.property x.property
  refine ⟨p,law,fun u x => smul_left_injective ℂ nz ?_,?_⟩
  · dsimp only
    rw [← law,← law,V.oneMode_symm_grading1 u.property x.property]
  · intro u ne
    obtain ⟨x,hx,h⟩ := exists_grading_one_pair rad u.property (fun e => ne (Subtype.ext e))
    refine ⟨⟨x,hx⟩,?_⟩
    change -D.form u x ≠ 0
    rw [InvariantForm.scale_form_apply,smul_eq_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero an) h)

private theorem diagonal_identity (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (p : LinearMap.BilinForm ℂ (V.grading 1))
    (pair : ∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum) (u : V.grading 1) :
    killingForm ℂ (V.grading 1) u u =
      ((finrank ℂ (V.grading 1) : ℂ) - 24) / 12 * p u u := by
  have := V.finrank 1
  let R := (p u).smulRight u
  let D := LieAlgebra.ad ℂ (V.grading 1) u
  let b : End ℂ (V.grading 1) := R + D.comp D + R - (p u u / 12) • 1
  have act (x : V.grading 1) : (b x).val = V.smul (quadratic V u (p u u)) 1 x := by
    have omegaX : V.smul V.conformalVector 1 x = x := by
      have t := V.L_zero_grading _ x.property
      rw [Int.cast_one,one_smul] at t
      exact t
    rw [quadratic,sub_eq_add_neg,← neg_smul,PreVertexAlgebra.smul_add_left,
      PreVertexAlgebra.smul_smul_left,omegaX,square_action,pair,
      PreVertexAlgebra.smul_smul_right,PreVertexAlgebra.smul_vacuum_neg_one,neg_smul]
    change ((p u x • u + D (D x) + p u x • u - (p u u / 12) • x : V.grading 1) : A) = _
    rw [sub_eq_add_neg]
    rfl
  have t := primary_trace_zero V sr hol charge (quadratic_mem V u (p u u))
    (quadratic_primary V sr charge u _ (pair u u)) b act
  unfold b R D at t
  rw [map_sub,map_add,map_add,map_smul,LinearMap.trace_smulRight,LinearMap.trace_one,
    smul_eq_mul,← killingForm_apply_apply] at t
  linear_combination t

theorem killing_identity (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) :
    ∃ p : LinearMap.BilinForm ℂ (V.grading 1),
      (∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum) ∧
      (∀ u, u ≠ 0 → ∃ x, p u x ≠ 0) ∧
      (∀ u x, killingForm ℂ (V.grading 1) u x =
        ((finrank ℂ (V.grading 1) : ℂ) - 24) / 12 * p u x) := by
  have := V.finrank 1
  obtain ⟨p,pair,symm,nd⟩ := pairing_exists V sr
  refine ⟨p,pair,nd,?_⟩
  intro u x
  have diag := diagonal_identity V sr hol charge p pair
  have t := diag (u+x)
  have sym : killingForm ℂ (V.grading 1) x u = killingForm ℂ (V.grading 1) u x :=
    LieModule.traceForm_comm ℂ _ _ x u
  simp only [map_add,LinearMap.add_apply,sym,symm x u] at t
  linear_combination (t - diag u - diag x) / 2

theorem semisimple_or_24 (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) :
    LieAlgebra.IsSemisimple ℂ (V.grading 1) ∨
      (finrank ℂ (V.grading 1) = 24 ∧ LieAlgebra.IsSolvable (V.grading 1)) := by
  have := V.finrank 1
  obtain ⟨p,_,nd,law⟩ := killing_identity V sr hol charge
  by_cases d : finrank ℂ (V.grading 1) = 24
  · exact Or.inr ⟨d,LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := ℂ)
      (fun x y _ => by rw [law,d]; norm_num)⟩
  left
  have nz : ((finrank ℂ (V.grading 1) : ℂ) - 24) / 12 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast d)) (by norm_num)
  have : LieAlgebra.IsKilling ℂ (V.grading 1) := by
    constructor
    apply le_bot_iff.mp
    intro u hu
    change u = 0
    by_contra ne
    obtain ⟨x,hx⟩ := nd u ne
    have t := (LieIdeal.mem_killingCompl ℂ _ ⊤).mp hu x (by trivial)
    have sym : killingForm ℂ (V.grading 1) x u = killingForm ℂ (V.grading 1) u x :=
      LieModule.traceForm_comm ℂ _ _ x u
    rw [sym,law] at t
    exact mul_ne_zero nz hx t
  infer_instance

#print axioms killing_identity
#print axioms semisimple_or_24
#check semisimple_or_24
end MonsterRoute.Canonical
