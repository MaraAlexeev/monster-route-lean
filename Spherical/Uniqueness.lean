import SpherePacking.Dim24.Uniqueness.BS81.KissingUniqueness

/-! A unit-sphere formulation of Bannai and Sloane's uniqueness
theorem. The design and classification theorems used here are from
Math, Inc.'s Sphere-Packing-Lean. This file uses that project's toolchain. -/

namespace SpherePacking.Dim24.Uniqueness.BS81
open scoped RealInnerProductSpace
abbrev Space24 := EuclideanSpace ℝ (Fin 24)

/-- Only the number of points, the unit radius and the angle bound enter.
The resulting congruence fixes the origin and may reverse orientation. -/
theorem unit_kissing_unique (X : Set Space24) (count : X.ncard = 196560)
    (unit : ∀ x ∈ X, ‖x‖ = 1)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x,y⟫ ≤ (1/2 : ℝ)) :
    ∃ e : Space24 ≃ₗᵢ[ℝ] Space24, e '' X = leechUnitCode := by
  have finite : X.Finite := by
    by_contra h
    have z := Set.Infinite.ncard (show X.Infinite from h)
    omega
  have code : IsSphericalCode 24 X (1/2 : ℝ) :=
    ⟨finite,fun x hx => unit x hx,fun x y hx hy => sep x hx y hy⟩
  have design := Thm14.thm14_eqCase24Pkg_of_optimal (C := X) code count
  exact thm15_isometry_to_leechUnitCode X design
    (Thm15.Lemma20.containsDn_all (C := X) design 24 (by decide) (by decide))

/-- In particular two configurations can be matched by one orthogonal map. -/
theorem orthogonal_match (X Y : Set Space24)
    (nx : X.ncard = 196560) (ny : Y.ncard = 196560)
    (ux : ∀ x ∈ X, ‖x‖ = 1) (uy : ∀ y ∈ Y, ‖y‖ = 1)
    (sx : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x,y⟫ ≤ (1/2 : ℝ))
    (sy : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ⟪x,y⟫ ≤ (1/2 : ℝ)) :
    ∃ e : Space24 ≃ₗᵢ[ℝ] Space24, e '' X = Y := by
  obtain ⟨a,ha⟩ := unit_kissing_unique X nx ux sx
  obtain ⟨b,hb⟩ := unit_kissing_unique Y ny uy sy
  refine ⟨a.trans b.symm,?_⟩
  change (b.symm ∘ a) '' X = Y
  rw [Set.image_comp,ha,← hb,← Set.image_comp]
  simp

#check unit_kissing_unique
#check orthogonal_match
#print axioms unit_kissing_unique
#print axioms orthogonal_match
#print axioms kissing_configuration_unique_24_bs81
end SpherePacking.Dim24.Uniqueness.BS81
