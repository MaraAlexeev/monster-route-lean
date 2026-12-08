import ThermalBound
import VOA.Modularity.TraceNonvanish
import VOA.Modularity.BuhlSpanningC2
import VOA.Modules.StronglyRational

/-! Relate the real thermal sum to LeanVOA's actual adjoint character.
A one-dimensional modular law acts trivially under S, by evaluation at i. -/
noncomputable section
namespace MonsterRoute.Thermal
open VOA Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def dims (n : ℕ) := finrank ℂ (V.grading (n:ℤ))
def Z (τ : UpperHalfPlane) :=
  qEvalAt (gradedDim (adjointModule V)) (0 - V.centralCharge/24) τ

theorem reciprocal (t : ℝ) (ht : 0 < t) :
    ModularGroup.S • imAxis t ht = imAxis t⁻¹ (inv_pos.mpr ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  apply UpperHalfPlane.ext
  change (-(Complex.I * (t:ℂ)))⁻¹ = Complex.I * ((t⁻¹ : ℝ) : ℂ)
  rw [Complex.ofReal_inv,inv_neg,mul_inv,Complex.inv_I,neg_mul,neg_neg]

theorem summable (h : StronglyRational V) (t : ℝ) (ht : 0 < t) :
    QSummableAt (gradedDim (adjointModule V)) (0 - V.centralCharge/24) (imAxis t ht) :=
  qSummable_gradedDim _ _
    (subexponentialCoeffs_adjoint_of_C2Cofinite V h.toStronglyFinite.vacuum_ne_zero h.c2Cofinite) _

theorem thermal_sum (h : StronglyRational V) (k : ℕ) (charge : V.centralCharge = 8*(k:ℂ))
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun n => ((dims V n : ℝ) * term k n t : ℝ)) (Z V (imAxis t ht)).re := by
  let b := 0 - V.centralCharge/24
  let τ := imAxis t ht
  let c := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * b)
  have s : Summable (fun n : ℕ => gradedDim (adjointModule V) (b+n) * qParam τ ^ n) :=
    summable V h t ht
  have eq (n : ℕ) : c * (gradedDim (adjointModule V) (b+n) * qParam τ ^ n) =
      (((dims V n : ℝ) * term k n t : ℝ) : ℂ) := by
    have dim : (adjointModule V).weight (0+(n:ℂ)) = V.grading (n:ℤ) := by
      rw [zero_add]
      change adjWeight V (n:ℂ) = _
      simpa using adjWeight_cast V (n:ℤ)
    unfold c b τ
    rw [gradedDim_shift,dim,qParam_imAxis,coe_imAxis,charge]
    unfold dims term
    push_cast
    rw [← Complex.exp_nat_mul,mul_left_comm,← Complex.exp_add]
    congr 2
    linear_combination ((2:ℂ) * Real.pi * t * (0-8*(k:ℂ)/24)) * Complex.I_mul_I
  have hs := Complex.hasSum_re (s.hasSum.mul_left c)
  change HasSum _ (Z V (imAxis t ht)).re at hs
  simp_rw [eq,Complex.ofReal_re] at hs
  exact hs

theorem low_of_scalar (h : StronglyRational V)
    (law : ∃ c : ℂ, ∀ τ : UpperHalfPlane, Z V (ModularGroup.S • τ) = c * Z V τ)
    (k : ℕ) (small : k = 1 ∨ k = 2) (charge : V.centralCharge = 8*(k:ℂ)) :
    V.grading 1 ≠ ⊥ := by
  obtain ⟨c,law⟩ := law
  have nz : Z V (imAxis 1 one_pos) ≠ 0 :=
    qEvalAt_gradedDim_ne_zero _ _ (hasConformalWeight_adjoint V h.toStronglyFinite.vacuum_ne_zero)
      1 one_pos (summable V h 1 one_pos)
  have fixed := law (imAxis 1 one_pos)
  rw [reciprocal] at fixed
  have one : c = 1 := mul_right_cancel₀ nz (fixed.symm.trans (by simp))
  have vac : 0 < dims V 0 := by
    have m := V.finrank 0
    have b : V.grading 0 ≠ ⊥ := by
      intro e
      have v := V.vacuum_mem
      rw [e,Submodule.mem_bot] at v
      exact h.toStronglyFinite.vacuum_ne_zero v
    have := Submodule.nontrivial_iff_ne_bot.mpr b
    exact finrank_pos
  have inv (t : ℝ) (ht : 0 < t) : series (dims V) k t⁻¹ = series (dims V) k t := by
    unfold series
    rw [(thermal_sum V h k charge _ (inv_pos.mpr ht)).tsum_eq,
      (thermal_sum V h k charge _ ht).tsum_eq,← reciprocal,law,one,one_mul]
  have first := first_positive (dims V) k small vac
    (fun t ht => (thermal_sum V h k charge t ht).summable) inv
  intro eq
  change 0 < finrank ℂ (V.grading 1) at first
  rw [eq] at first
  simp at first

#print axioms low_of_scalar
end MonsterRoute.Thermal
