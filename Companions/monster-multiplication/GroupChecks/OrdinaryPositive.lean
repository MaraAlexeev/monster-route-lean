import OrdinaryBar
noncomputable section
namespace MonsterRoute.AxisClass.Spin
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine VOA.Moonshine.Nondeg
open VOA.Moonshine.InvForm HeisenbergN MvPolynomial
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Positivity on the diagonal identifies the real structure on the
bilinear form, including when the two vectors lie in different grades. -/
theorem real_structure (B : LinearMap.BilinForm ℂ M) (J : M →ₗ⋆[ℂ] M)
    (sym : ∀ x y, B x y = B y x) (twice : ∀ x, J (J x) = x)
    (pos : ∀ x, x ≠ 0 → ∃ z : ℝ, 0 < z ∧ B (J x) x = (z:ℂ)) :
    ∀ x y, B (J x) (J y) = conj (B x y) := by
  have real (x) : conj (B (J x) x) = B (J x) x := by
    by_cases h : x=0
    · simp [h]
    obtain ⟨a,_,e⟩ := pos x h
    rw [e,Complex.conj_ofReal]
  have herm (x y) : B (J x) y = conj (B (J y) x) := by
    have p := real (x+y)
    have q := real (x+Complex.I • y)
    simp only [map_add,map_smulₛₗ,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,RingHom.id_apply,map_mul,Complex.conj_I,map_neg,neg_mul,mul_neg,neg_neg,
      ← mul_assoc,Complex.I_mul_I,neg_one_mul,real] at p q
    have r : B (J x) y - B (J y) x =
        conj (B (J y) x) - conj (B (J x) y) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination -q
    linear_combination (-1/2:ℂ) * p + (1/2:ℂ) * r
  intro x y
  rw [herm,twice,sym y x]

variable (L : VOA.IntegralLattice.{0})

theorem charge_sum (f g : L.carrier →₀ ℂ) :
    chForm L f g = ∑ a ∈ g.support, g a * (chSign L a * f (-a)) := by
  rw [chForm_symm]
  conv_lhs => lhs; rhs; rw [← Finsupp.sum_single g]
  rw [Finsupp.sum,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => chForm_single L a _ _

theorem expand_lat (x : LC L) :
    x = ∑ d ∈ (coordinates L x).support,
      monomial d 1 ⊗ₜ[ℂ] (coordinates L x d) := by
  have h := (coordinates L).symm_apply_apply x
  unfold coordinates at h
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
  exact h.symm

theorem fixed_entry (x : LC L) (fix : thetaLat L x = x)
    (d : Index (rank L)) (a : L.carrier) :
    entry L d (-a) x = (-1:ℂ)^d.degree * entry L d a x := by
  have h := entry_theta L d (-a) x
  rwa [fix,neg_neg] at h

theorem positive_block (x : LC L) (fix : thetaLat L x = x)
    (d : Index (rank L)) (live : coordinates L x d ≠ 0) :
    ∃ z : ℝ, 0 < z ∧
      latForm L (latBar L x) (monomial d 1 ⊗ₜ[ℂ] (coordinates L x d)) = (z:ℂ) := by
  classical
  obtain ⟨b,hb,e⟩ := ordinary_weight d
  let f := coordinates L x d
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr live
  refine ⟨∑ a ∈ f.support, b * Complex.normSq (f a),
    Finset.sum_pos (fun a h => mul_pos hb (Complex.normSq_pos.mpr
      (Finsupp.mem_support_iff.mp h))) hs,?_⟩
  rw [latForm_monomial_right,charge_sum,e,Finset.mul_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((-1:ℂ)^d.degree * b) * (f a * (chSign L a * entry L d (-a) (latBar L x))) = _
  rw [entry_bar,chSign_neg,fixed_entry L x fix,map_mul,map_pow,map_neg,map_one,
    Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  change ((-1:ℂ)^d.degree * b) * (f a * (chSign L a *
    (chSign L a * ((-1:ℂ)^d.degree * conj (f a))))) = _
  have h : (-1:ℂ)^d.degree * (-1:ℂ)^d.degree = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  calc
    _ = (chSign L a * chSign L a) * ((-1:ℂ)^d.degree * (-1:ℂ)^d.degree) *
          (b * (conj (f a) * f a)) := by ring
    _ = _ := by rw [sign_square,h,one_mul,one_mul]

theorem lat_positive (x : LC L) (fix : thetaLat L x = x) (hx : x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ latForm L (latBar L x) x = (z:ℂ) := by
  classical
  have hn : (coordinates L x).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hx ((coordinates L).injective (h.trans (map_zero _).symm)))
  choose! z hz he using fun d (h : d ∈ (coordinates L x).support) =>
    positive_block L x fix d (Finsupp.mem_support_iff.mp h)
  refine ⟨_,Finset.sum_pos hz hn,?_⟩
  conv_lhs => rhs; rw [expand_lat L x]
  rw [map_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl he

theorem Upositive (x : VPlus) (hx : x ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ leechBV (Ubar x) x = (z:ℂ) := by
  rw [leechBV_eq_plusForm,plusForm_apply]
  exact lat_positive leech x.val ((mem_leechVOAPlus_iff _).mp x.property)
    (fun h => hx (Subtype.ext h))

theorem Ubar_form (x y : VPlus) : leechBV (Ubar x) (Ubar y) = conj (leechBV x y) := by
  refine real_structure leechBV Ubar ?_ Ubar_twice Upositive x y
  intro a b
  rw [leechBV_eq_plusForm,plusForm_apply,plusForm_apply,latForm_symm]

#print axioms real_structure
#print axioms Upositive
#print axioms Ubar_form
end MonsterRoute.AxisClass.Spin
