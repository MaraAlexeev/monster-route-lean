import CubeLabel
import ActualTests
import CurrentFromExtensions

/-! Recover the normalized S transformation on the actual vacuum
characters, hence the exact multiplicity of the reflecting weight. -/
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion Module

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}

theorem normalized_of_label (fin : C2Cofinite U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (label : ∃ g : Plane p ≃+ Plane p,
      TestLaw Test.k (fun i x z => col (actual simple) z i x) g) : NormalizedS L := by
  obtain ⟨g,law⟩ := label
  have v (z : ℂ) (hz : z ∈ upper) :
      actual simple (vacuumTest U) z = entries (dimensions L) z := by
    refine (actual_vacuum simple ⟨z,hz⟩).trans ?_
    funext a j
    exact (s.series fin charge a j ⟨z,hz⟩).tsum_eq.symm
  have inv : Inversion (dimensions L) := by
    apply force_S (s.grades quiet)
      (fun a j z hz => (s.series fin charge a j ⟨z,hz⟩).summable)
      (live_grade s 0) g law.relations
    intro z hz
    funext x
    have h := law.S (vacuumTest U) x z hz
    rw [show (vacuumTest U).k = 0 from rfl,pow_zero,one_mul,col,col,
      v _ (invert_mem hz),v _ hz] at h
    exact h
  have e (z : UpperHalfPlane) : values L z = entries (dimensions L) z :=
    (actual_vacuum simple z).symm.trans (v z z.im_pos)
  intro z
  rw [e,e]
  exact inv.S z z.im_pos

theorem cube_S (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (cube : Cube Test.k (actual simple)) : NormalizedS L :=
  normalized_of_label sr.c2Cofinite charge s simple quiet
    (cube.label (actual_tests sr charge s simple faithful))

theorem cube_dimension (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥)
    (cube : Cube Test.k (actual simple)) :
    finrank ℂ ((L (1,-1)).isMod.weight (1-1/(p:ℂ))) = 1 :=
  reflecting_dimension s (s.inversion sr.c2Cofinite charge
    (cube_S sr charge s simple faithful quiet cube)) quiet

#print axioms normalized_of_label
#print axioms cube_S
#print axioms cube_dimension
end MonsterRoute.Three
