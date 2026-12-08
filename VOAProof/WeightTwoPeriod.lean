import UpperPrimitive
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A holomorphic differential invariant under S and T has zero
horizontal period. The argument allows a pole at the cusp. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex

theorem nz_upper {z : ℂ} (hz : z ∈ upper) : z ≠ 0 := by
  rintro rfl
  simp [upper] at hz

theorem translate_mem {z : ℂ} (hz : z ∈ upper) : z+1 ∈ upper := by
  simpa [upper] using hz

theorem invert_mem {z : ℂ} (hz : z ∈ upper) : -z⁻¹ ∈ upper := by
  change 0 < (-z⁻¹).im
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos (show 0 < z.im from hz) (normSq_pos.mpr (nz_upper hz))

private theorem diff_constant {G : ℂ → ℂ}
    (h : ∀ z ∈ upper, HasDerivAt G 0 z) : ∃ c, ∀ z ∈ upper, G z = c :=
  open_upper.exists_is_const_of_deriv_eq_zero upper_connected
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv)

private def rot (z : ℂ) := -(z+1)⁻¹
private theorem rot_mem {z : ℂ} (h : z ∈ upper) : rot z ∈ upper :=
  invert_mem (translate_mem h)

private theorem cube {z : ℂ} (h : z ∈ upper) : rot (rot (rot z)) = z := by
  have h₁ := nz_upper h
  have h₂ := nz_upper (translate_mem h)
  have h₃ := nz_upper (translate_mem (rot_mem h))
  have mid : rot (rot z) = -(z+1)/z := by
    unfold rot at *
    rw [neg_eq_iff_eq_neg, inv_eq_iff_eq_inv]
    field_simp
    ring
  rw [mid,rot,neg_eq_iff_eq_neg,inv_eq_iff_eq_inv]
  field_simp
  ring

theorem periodic_primitive {D : ℂ → ℂ}
    (hol : DifferentiableOn ℂ D upper)
    (S : ∀ z ∈ upper, D (-z⁻¹) = z^2 * D z)
    (T : ∀ z ∈ upper, D (z+1) = D z) :
    ∃ G, (∀ z ∈ upper, HasDerivAt G (D z) z) ∧ ∀ z ∈ upper, G (z+1) = G z := by
  obtain ⟨G,hG⟩ := upper_primitive hol
  have hi : I ∈ upper := by simp [upper]
  obtain ⟨s,hs⟩ := diff_constant (G := fun z => G (-z⁻¹) - G z) (by
    intro z hz
    have ne := nz_upper hz
    have der := ((hG _ (invert_mem hz)).comp z
      (((hasDerivAt_id' z).inv ne).neg)).sub (hG z hz)
    have eq : D (-z⁻¹) * -(-1 / z ^ 2) - D z = 0 := by
      rw [S z hz]
      field_simp
      ring
    rw [eq] at der
    exact der)
  have zero : s = 0 := by simpa using (hs I hi).symm
  obtain ⟨t,ht⟩ := diff_constant (G := fun z => G (z+1) - G z) (by
    intro z hz
    have der := ((hG _ (translate_mem hz)).comp z
      ((hasDerivAt_id' z).add_const 1)).sub (hG z hz)
    rw [T z hz, mul_one, sub_self] at der
    exact der)
  have step (z) (hz : z ∈ upper) : G (rot z) - G z = t := by
    unfold rot
    linear_combination hs (z+1) (translate_mem hz) + ht z hz + zero
  have last := step _ (rot_mem (rot_mem hi))
  rw [cube hi] at last
  have tz : t = 0 := by
    linear_combination -(step I hi + step _ (rot_mem hi) + last) / 3
  exact ⟨G,hG,fun z hz => sub_eq_zero.mp ((ht z hz).trans tz)⟩

theorem zero_period {D : ℂ → ℂ}
    (hol : DifferentiableOn ℂ D upper)
    (S : ∀ z ∈ upper, D (-z⁻¹) = z^2 * D z)
    (T : ∀ z ∈ upper, D (z+1) = D z)
    {z : ℂ} (hz : z ∈ upper) :
    (∫ x : ℝ in 0..1, D (z+x)) = 0 := by
  obtain ⟨G,dG,hG⟩ := periodic_primitive hol S T
  have mem (x : ℝ) : z+x ∈ upper := by simpa [upper] using hz
  have der (x : ℝ) : HasDerivAt (fun t : ℝ => G (z+t)) (D (z+x)) x := by
    have h := (dG _ (mem x)).comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).const_add z)
    rw [mul_one] at h
    exact h.comp_ofReal
  have cont : Continuous (fun t : ℝ => D (z+t)) :=
    hol.continuousOn.comp_continuous (continuous_const.add continuous_ofReal) mem
  simpa [hG z hz] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => der x) (cont.intervalIntegrable 0 1)

#print axioms periodic_primitive
#print axioms zero_period
end MonsterRoute.Torsion
