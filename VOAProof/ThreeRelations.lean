import ThreeLabels
import WeightTwoPeriod

/-! Recover the modular relations on the labels from the transformation
of separating tests. Each insertion retains its own square weight. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion
variable {p : ℕ} [Fact p.Prime] {I : Type}

structure TestLaw (k : I → ℕ) (F : I → Plane p → ℂ → ℂ) (g : Plane p ≃+ Plane p) : Prop where
  sep : ∀ x y, (∀ i z, z ∈ upper → F i x z = F i y z) → x = y
  S : ∀ i x z, z ∈ upper → F i x (-z⁻¹) = z^(k i) * F i (g x) z
  T : ∀ i x z, z ∈ upper → F i x (z+1) = F i (shear x) z

private def turn (z : ℂ) := -(z+1)⁻¹

private theorem inside {z : ℂ} (hz : z ∈ upper) : turn z ∈ upper :=
  invert_mem (translate_mem hz)

private theorem turns {z : ℂ} (hz : z ∈ upper) :
    turn (turn (turn z)) = z ∧ (turn (turn z)+1)*(turn z+1)*(z+1) = -1 := by
  have nz := nz_upper hz
  have u := nz_upper (translate_mem hz)
  have v := nz_upper (translate_mem (inside hz))
  have mid : turn (turn z) = -(z+1)/z := by
    unfold turn at *
    rw [neg_eq_iff_eq_neg,inv_eq_iff_eq_inv]
    field_simp
    ring
  rw [mid]
  constructor
  · rw [turn,neg_eq_iff_eq_neg,inv_eq_iff_eq_inv]
    field_simp
    ring
  · unfold turn
    field_simp
    ring

theorem TestLaw.relations {k : I → ℕ} {F : I → Plane p → ℂ → ℂ} {g : Plane p ≃+ Plane p}
    (h : TestLaw k F g) : Relations g := by
  have twice (i x z) (hz : z ∈ upper) :
      F i x z = (-1:ℂ)^(k i)*F i (g (g x)) z := by
    have e := h.S i x _ (invert_mem hz)
    rw [inv_neg,inv_inv,neg_neg,h.S i (g x) _ hz,← mul_assoc,← mul_pow,
      neg_mul,inv_mul_cancel₀ (nz_upper hz)] at e
    exact e
  constructor
  · intro x
    apply h.sep
    intro i z hz
    have e := twice i x _ (translate_mem hz)
    rw [h.T _ _ _ hz,h.T _ _ _ hz,twice i (shear x) z hz] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e
  · intro x
    apply h.sep
    intro i z hz
    have step (a w) (hw : w ∈ upper) :
        F i a (turn w) = (w+1)^(k i) * F i (shear (g a)) w := by
      rw [turn,h.S _ _ _ (translate_mem hw), h.T _ _ _ hw]
    have e := step x _ (inside (inside hz))
    rw [step _ _ (inside hz),step _ _ hz,← mul_assoc,← mul_assoc,← mul_pow,← mul_pow,
      (turns hz).1,(turns hz).2,twice i x z hz] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e.symm

#print axioms TestLaw.relations
end MonsterRoute.Three
