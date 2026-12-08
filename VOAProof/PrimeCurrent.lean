import ReflectingWeight
import ModuleCharacters

/-! The sole modular hypothesis now concerns inversion of LeanVOA's
qEvalAt characters. Convergence follows from C₂-cofiniteness. -/
noncomputable section
namespace MonsterRoute.Torsion
open VOA Module
variable {p : ℕ} [hp : Fact p.Prime]
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {L : ZMod p × ZMod p → LWModule U}

def values (L : ZMod p × ZMod p → LWModule U) (z : UpperHalfPlane) (a j : ZMod p) :=
  moduleValue (L (a,j)) z

def NormalizedS (L : ZMod p × ZMod p → LWModule U) : Prop :=
  ∀ z : UpperHalfPlane, values L ⟨-(z:ℂ)⁻¹, invert_mem (z := (z:ℂ)) z.im_pos⟩ = splitS (values L z)

theorem Spectrum.inversion (s : Spectrum L) (fin : C2Cofinite U)
    (charge : U.centralCharge = 24) (inv : NormalizedS L) :
    Inversion (dimensions L) := by
  have v (z : UpperHalfPlane) : entries (dimensions L) z = values L z := by
    funext a j
    exact (s.series fin charge a j z).tsum_eq
  refine ⟨fun a j z hz => (s.series fin charge a j ⟨z,hz⟩).summable, ?_⟩
  intro z hz
  exact (v ⟨-z⁻¹,invert_mem hz⟩).trans
    ((inv ⟨z,hz⟩).trans (congrArg splitS (v ⟨z,hz⟩).symm))

/-- A nonzero vector at exactly the weight needed by the reflection,
in the very same ordinary module family. -/
theorem prime_current (s : Spectrum L) (fin : C2Cofinite U)
    (charge : U.centralCharge = 24) (inv : NormalizedS L)
    (quiet : ∀ a j, a = 0 ∨ j = 0 → (L (a,j)).isMod.weight 1 = ⊥) :
    (L (1,-1)).isMod.weight (1-1/(p:ℂ)) ≠ ⊥ :=
  reflecting_weight s (s.inversion fin charge inv) quiet

#print axioms Spectrum.inversion
#print axioms prime_current
end MonsterRoute.Torsion
