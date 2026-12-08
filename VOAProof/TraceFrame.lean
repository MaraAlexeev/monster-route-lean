import LeechLines
import VOA.Moonshine.MoonshineCNGriessUntwistedBasis

/-! Polarization in Conway coordinates. A nonnegative trace on the
axes and their pairwise sums and differences detects the entire
quadratic space. No choice of a real form on the target is needed. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine SigmaTop GriessDictionary ConwayNorton.M8
open Matrix

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def quad (a b : leech.carrier) : VPlus := dV a b

theorem quad_swap (a b) : quad a b = quad b a := by
  unfold quad
  rw [dV_eq_frameQuad,dV_eq_frameQuad,← frameQuad_transpose]
  congr 1
  ext i j
  simp [vecMulVec_apply,mul_comm]

theorem quad_add (a b) : quad (a+b) (a+b) =
    quad a a + quad b b + (2 : ℂ) • quad a b := by
  rw [two_smul]
  conv_rhs => rhs; rhs; rw [quad_swap]
  simp only [quad,dV_eq_frameQuad,← map_add]
  congr 1
  ext i j
  simp only [Matrix.add_apply,vecMulVec_apply,chargeCoord_add]
  ring

theorem quad_diff (a b) : quad (a + -b) (a + -b) =
    quad a a + quad b b - (2 : ℂ) • quad a b := by
  rw [two_smul]
  conv_rhs => rhs; rhs; rw [quad_swap]
  simp only [quad,dV_eq_frameQuad,← map_add,← map_sub]
  congr 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply,chargeCoord_add,chargeCoord_neg]
  ring

theorem total_quad :
    (∑ i, quad (conwayAxis i) (conwayAxis i)) =
      (16 : ℂ) • leechVOAPlus.conformalVector := by
  have h : conwayQuad 1 = frameQuad 1 := by
    rw [conwayQuad_apply,conwayToFrame_apply,Matrix.mul_one,conwayFrame_mul_transpose,
      smul_smul,inv_mul_cancel₀ (by norm_num : (8 : ℂ) ≠ 0),one_smul]
  have w : leechVOAPlus.conformalVector = (1/2 : ℂ) • frameQuad 1 := by
    rw [frameQuad_apply]
    simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,Finset.smul_sum]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact omega_sum leech leech_even leech_posDef
  rw [w,← h,conwayQuad_eq_sum_dV]
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,smul_smul]
  norm_num [quad]

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  (f : VPlus →ₗ[ℂ] M) (t : VPlus →ₗ[ℂ] ℂ)

/-- Only lengths squared 8 and 16 enter the polarization. -/
theorem trace_frame
    (test : ∀ a : leech.carrier, leech.form a a = 8 ∨ leech.form a a = 16 →
      0 ≤ (t (quad a a)).re ∧ ((t (quad a a)).re = 0 → f (quad a a) = 0))
    (zero : (t leechVOAPlus.conformalVector).re = 0) :
    ∀ A, f (frameQuad A) = 0 := by
  have axis (i) := test (conwayAxis i) (.inl (by rw [form_conwayAxis_conwayAxis,ite_eq_left rfl]))
  have s : ∑ i, (t (quad (conwayAxis i) (conwayAxis i))).re = 0 := by
    rw [← Complex.re_sum,← map_sum,total_quad,map_smul,smul_eq_mul]
    simp [Complex.mul_re,zero]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (axis i).1)).mp s
  have d (i) := (axis i).2 (z i (Finset.mem_univ _))
  have cross (i j) : f (quad (conwayAxis i) (conwayAxis j)) = 0 := by
    by_cases eq : i = j
    · subst j; exact d i
    have p := test (conwayAxis i + conwayAxis j) (.inr (by
      simp [map_add,LinearMap.add_apply,form_conwayAxis_conwayAxis,eq,Ne.symm eq]))
    have n := test (conwayAxis i + -conwayAxis j) (.inr (by
      simp [map_add,LinearMap.add_apply,LinearMap.neg_apply,form_conwayAxis_conwayAxis,eq,Ne.symm eq]))
    rw [quad_add] at p
    rw [quad_diff] at n
    simp only [map_add,map_sub,map_smul,smul_eq_mul,Complex.add_re,Complex.sub_re,
      Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,z i (Finset.mem_univ _),
      z j (Finset.mem_univ _),d] at p n
    have e := p.2 (by linarith [p.1,n.1])
    simpa using (smul_eq_zero.mp (show (2 : ℂ) • f (quad (conwayAxis i) (conwayAxis j)) = 0
      by simpa using e)).resolve_left (by norm_num)
  intro A
  rw [frameQuad_eq_conwayQuad,conwayQuad_eq_sum_dV]
  unfold quad at cross
  simp only [map_smul,map_sum,cross,smul_zero,Finset.sum_const_zero]

#print axioms trace_frame
end MonsterRoute.Canonical.ZhuTest
