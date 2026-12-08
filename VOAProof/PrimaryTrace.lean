import Character24
import VOA.Modularity.BlockGrowth
import VOA.Modularity.SqGradedBlock
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! The trace of a primary weight-two state on the currents vanishes.
Zhu gives weight two, the vacuum removes the pole, and the space of
level-one modular forms of weight two is zero. -/
noncomputable section
namespace MonsterRoute.Canonical
open scoped MatrixGroups Manifold ModularForm
open VOA VOA.VHat VOA.VHat.DLM3 VOA.Moonshine UpperHalfPlane ModularForm Filter Topology
open Thermal

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def insertion (v : A) := qEvalAt (torusOnePoint (adjointModule V) v) (0 - V.centralCharge / 24)

theorem insertion_law (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (v : A) (hv : v ∈ sqWeightSpace V ((2:ℕ):ℂ))
    (γ : SL(2,ℤ)) (τ : ℍ) :
    insertion V v (γ • τ) = autFactor γ τ ^ 2 * insertion V v τ := by
  have : Finite (Φ V) := hol.1.finitelyManyIrred
  obtain ⟨D,f,h,law⟩ := zhuModularity_pinned_of_C2Cofinite_voaPBW
    (fun _ : Unit => adj V sr) (fun _ => 0) sr.c2Cofinite
    (VOA.Huang.ZhuSemisimple.isSemisimpleRing_A_of_admissiblyRational
      (voaPBWBottomProjection (parabolicRepOfAMod V (regularAMod V))) sr.rational)
    (by rw [hol.2]; rfl)
    (fun _ => hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
    (fun j k ne => (ne (Subsingleton.elim j k)).elim)
  let i := imAxis 1 one_pos
  have nz : Z V i ≠ 0 :=
    qEvalAt_gradedDim_ne_zero _ _ (hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero)
      1 one_pos (Thermal.summable V sr 1 one_pos)
  have vac := law γ 0 V.vacuum (vacuum_mem_sqWeightSpace_zero V) () i
  rw [f,h,pow_zero,one_mul,Fintype.sum_unique] at vac
  simp only [traceFun,torusOnePoint_vacuum,torusPartition] at vac
  change Z V (γ • i) = D.rep γ () () * Z V i at vac
  have form := (charge24_formula V sr hol charge).1
  have same := form (γ • i)
  rw [jInvariant_smul] at same
  have z := sub_left_inj.mp (same.trans (form i).symm)
  rw [z] at vac
  have one : D.rep γ () () = 1 := mul_right_cancel₀ nz (vac.symm.trans (one_mul _).symm)
  have t := law γ 2 v hv () τ
  rw [f,h,Fintype.sum_unique,one,one_mul] at t
  exact t

private theorem weight_two_vanish (f : ℍ → ℂ) (c : ℕ → ℂ)
    (s : ∀ τ, HasSum (fun n => c n * qFun τ ^ n) (f τ)) (md : MDiff f)
    (law : ∀ γ τ, f (γ • τ) = autFactor γ τ ^ 2 * f τ) : ∀ n, c n = 0 := by
  have inv (γ : SL(2,ℤ)) : f ∣[(2:ℤ)] γ = f := by
    funext τ
    rw [SL_slash_apply,law,autFactor_eq_denom]
    have nz := denom_ne_zero (γ : GL (Fin 2) ℝ) τ
    change _ * _ * (denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2:ℤ)) = _
    rw [zpow_neg,zpow_ofNat]
    field_simp
  have b := isBoundedAtImInfty_of_hasSum_qExpansion (f := f) (c := c) one_pos (fun τ => s τ)
  let F : ModularForm 𝒮ℒ 2 :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ,e⟩ => e ▸ inv γ
      holo' := md
      bdd_at_cusps' := fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
        (fun γ _ => (inv γ).symm ▸ b) }
  have zero : F = 0 := rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F
  have e : f = fun _ => 0 := congrArg (fun g : ModularForm 𝒮ℒ 2 => (g : ℍ → ℂ)) zero
  exact zero_coeffs c (fun τ => by simpa only [e] using s τ)

theorem insertion_coeff_zero (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (v : A) (hv : v ∈ sqWeightSpace V ((2:ℕ):ℂ))
    (pole : torusOnePoint (adjointModule V) v (0 - V.centralCharge/24) = 0) :
    ∀ n : ℕ, torusOnePoint (adjointModule V) v (0 - V.centralCharge/24 + ((n+1:ℕ):ℂ)) = 0 := by
  let b := 0 - V.centralCharge/24
  let a := torusOnePoint (adjointModule V) v
  have grow := onePointSubexp_of_c2 V (adjointModule V)
    (hasConformalWeight_adjoint V sr.toStronglyFinite.vacuum_ne_zero) V.vacuum_grade.le sr.c2Cofinite v
  have md : MDiff (insertion V v) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (differentiableOn_qEvalC a b grow).congr fun w hw => ?_
    simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw,insertion]
    exact (qEvalC_coe a b (⟨w,hw⟩ : ℍ)).symm
  have series (τ : ℍ) :
      HasSum (fun n : ℕ => a (b+((n+1:ℕ):ℂ)) * qFun τ ^ n) (insertion V v τ) := by
    have nz : qFun τ ≠ 0 := Complex.exp_ne_zero _
    have eq : VOA.qParam τ = qFun τ := by simp [VOA.qParam,qFun,Function.Periodic.qParam]
    have p : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (τ:ℂ) * b) = (qFun τ)⁻¹ := by
      rw [show b = -1 by unfold b; rw [charge]; norm_num,mul_neg_one,Complex.exp_neg,← eq]
      rfl
    have s : Summable (fun n : ℕ => a (b+n) * VOA.qParam τ ^ n) :=
      qSummableAt_of_subexponential _ _ grow τ
    have t := (hasSum_nat_add_iff' 1).mpr s.hasSum
    have z : a b = 0 := pole
    simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,add_zero,z,zero_mul,sub_zero] at t
    change HasSum _ (Complex.exp (_ * b) * ∑' n : ℕ, a (b+n) * VOA.qParam τ ^ n)
    rw [p,mul_comm]
    simpa only [eq,pow_succ,mul_assoc,mul_inv_cancel₀ nz,mul_one] using t.mul_right (qFun τ)⁻¹
  exact weight_two_vanish _ _ series md (insertion_law V sr hol charge v hv)

/-- Read an adjoint one-point coefficient on the actual integer grade.
The projection in the definition of the trace is redundant on this grade. -/
private theorem same_trace (P Q : Submodule ℂ A) (eq : P = Q)
    (a : Module.End ℂ P) (b : Module.End ℂ Q) (r : Module.End ℂ A)
    (ha : ∀ x, (a x).val = r x) (hb : ∀ x, (b x).val = r x) :
    LinearMap.trace ℂ _ a = LinearMap.trace ℂ _ b := by
  subst Q
  rw [show a = b from LinearMap.ext fun x => Subtype.ext ((ha x).trans (hb x).symm)]

theorem read_trace {v : A} (hv : v ∈ V.grading 2) (n : ℤ)
    (b : Module.End ℂ (V.grading n)) (hb : ∀ x, (b x).val = V.smul v 1 x) :
    torusOnePoint (adjointModule V) v (0 - V.centralCharge/24 + (n:ℂ)) =
      LinearMap.trace ℂ _ b := by
  let N := adjointModule V
  change LinearMap.trace ℂ _ (weightBlock N (oMod N v)
    (0 - V.centralCharge/24 + (n:ℂ) + V.centralCharge/24)) = _
  rw [show 0 - V.centralCharge/24 + (n:ℂ) + V.centralCharge/24 = (n:ℂ) by ring,
    oMod_homogeneous N hv]
  have eq : N.weight (n:ℂ) = V.grading n := adjWeight_cast V n
  refine same_trace _ _ eq _ _ (V.zeroMode v 2) ?_ hb
  intro x
  have m : V.zeroMode v 2 x ∈ N.weight (n:ℂ) := by
    exact eq.ge (V.zeroMode_mem_grading hv (eq.le x.property))
  exact congrArg Subtype.val (internalProjTo_coe N.isInternal _ ⟨_,m⟩)

theorem primary_trace_at (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) {v : A} (hv : v ∈ V.grading 2)
    (prim : ∀ n : ℤ, 1 ≤ n → V.L n v = 0)
    (n : ℕ) (b : Module.End ℂ (V.grading ((n+1:ℕ):ℤ))) (hb : ∀ x, (b x).val = V.smul v 1 x) :
    LinearMap.trace ℂ _ b = 0 := by
  have pole := read_trace V hv 0 0 (by
    intro x
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (V.vacuum_grade.le x.property)
    rw [← e,PreVertexAlgebra.smul_smul_right,V.smul_vacuum_nonneg _ (by decide),smul_zero]
    rfl)
  rw [map_zero,Int.cast_zero,add_zero] at pole
  rw [← read_trace V hv _ b hb,Int.cast_natCast]
  refine insertion_coeff_zero V sr hol charge _ ?_ pole n
  simpa using mem_sqWeightSpace_of_round_primary V hv prim

theorem primary_trace_zero (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) {v : A} (hv : v ∈ V.grading 2)
    (prim : ∀ n : ℤ, 1 ≤ n → V.L n v = 0)
    (b : Module.End ℂ (V.grading 1)) (hb : ∀ x, (b x).val = V.smul v 1 x) :
    LinearMap.trace ℂ _ b = 0 := by
  exact primary_trace_at V sr hol charge hv prim 0 b hb

#print axioms primary_trace_at
#print axioms primary_trace_zero
end MonsterRoute.Canonical
