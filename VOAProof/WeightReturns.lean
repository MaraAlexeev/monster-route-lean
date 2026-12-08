import GradedReturns

/-! The degree equation for transformed old-output modes suffices to
separate different weights. A choice of opposite charge isolates a row.
The numerator is the *vertical* numerator on the denominator-two grid. -/
noncomputable section
namespace MonsterRoute.Fractional.Column.OldReturns
open VOA Module
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {A M B I : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra A} {g : Aut V}
    (S : I × ℂ → Submodule ℂ M) (W : ℤ → Submodule ℂ B)
    (read : A → ℤ → M →ₗ[ℂ] B)

/-- For each live row and weight choose one opposite insertion with a
surviving transformed coefficient. The support condition only concerns
that insertion and that numerator. -/
def ByWeight (g : Aut V) : Prop :=
  ∀ i h x, x ∈ S (i,h) → x ≠ 0 →
    ∃ j u, u ∈ g.twistedEigenspace 2 j ∧ ∃ k : ℤ, (k+j)%2 = 0 ∧ read u k x ≠ 0 ∧
      ∃ m : ℤ, ∀ a r y, y ∈ S (a,r) → read u k y ≠ 0 →
        a = i ∧ ∃ d : ℤ, (k:ℂ) = 2*((m:ℂ)+r-d-1) ∧ read u k y ∈ W d

theorem separate_weight (h : ByWeight S W read g) : SeparatedOnGrades S W read g := by
  rintro ⟨i,r⟩ x m n
  obtain ⟨j,u,p,k,q,l,b,c⟩ := h i r x m n
  obtain ⟨_,d,eq,md⟩ := c _ _ _ m l
  refine ⟨j,u,p,k,q,l,d,md,?_⟩
  rintro ⟨a,t⟩ ne y my
  by_cases z : read u k y = 0
  · exact Or.inl z
  obtain ⟨rfl,f,e,mf⟩ := c _ _ _ my z
  refine Or.inr ⟨f,?_,mf⟩
  rintro rfl
  apply ne
  have rt : t = r := by linear_combination (eq-e)/2
  rw [rt]

def of_weight [DecidableEq I] (s : DirectSum.IsInternal S) (w : DirectSum.IsInternal W)
    (sep : ByWeight S W read g) : OldReturns g M B :=
  of_grades S W read s w (separate_weight S W read sep)

#print axioms separate_weight
#print axioms of_weight
end MonsterRoute.Fractional.Column.OldReturns
