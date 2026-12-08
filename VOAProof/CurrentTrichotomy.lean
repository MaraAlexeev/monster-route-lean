import SecondTrace
import SolvableTrace

/-! The weight-one alternatives at charge 24. The second trace is
essential when the Killing form vanishes. It forces the solvable algebra
to be abelian, without any input from lattice or VOA classification. -/
namespace MonsterRoute.Canonical
open VOA Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem second_trace (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (dim : finrank ℂ (V.grading 1) = 24)
    (p : LinearMap.BilinForm ℂ (V.grading 1))
    (pair : ∀ u x : V.grading 1, V.smul u 1 x = p u x • V.vacuum)
    (symm : ∀ u x, p u x = p x u) (u x : V.grading 1) :
    LinearMap.trace ℂ _ ((currentRep V 2 u).comp (currentRep V 2 x)) = 32760 * p u x := by
  have := V.finrank 2
  let D := currentRep V 2
  have diag (v) : LinearMap.trace ℂ _ ((D v).comp (D v)) = 32760 * p v v :=
    second_diagonal V sr hol charge dim p pair v
  have t := diag (u+x)
  simp only [map_add,LinearMap.add_apply,LinearMap.add_comp,LinearMap.comp_add,symm x u] at t
  have flip : LinearMap.trace ℂ _ ((D x).comp (D u)) =
      LinearMap.trace ℂ _ ((D u).comp (D x)) := LinearMap.trace_comp_comm' _ _
  rw [flip] at t
  linear_combination (t - diag u - diag x) / 2

theorem abelian_of_solvable (sr : StronglyRational V) (hol : Holomorphic V)
    (charge : V.centralCharge = 24) (dim : finrank ℂ (V.grading 1) = 24)
    (sol : LieAlgebra.IsSolvable (V.grading 1)) : Comm V := by
  have := V.finrank 2
  obtain ⟨p,pair,symm,nd⟩ := pairing_exists V sr
  let D := currentRep V 2
  have mixed := second_trace V sr hol charge dim p pair symm
  intro u v
  by_contra ne
  obtain ⟨x,hx⟩ := nd _ ne
  have z : LinearMap.trace ℂ _ ((D x).comp (D ⁅u,v⁆)) = 0 := by
    let := LieRingModule.compLieHom (V.grading 2) D
    let := LieModule.compLieHom (V.grading 2) D
    exact solvable_trace x u v (V.grading 2)
  unfold D at z
  rw [mixed,symm] at z
  exact mul_ne_zero (by norm_num : (32760:ℂ) ≠ 0) hx z

theorem current_trichotomy (X : Obj) (h : Good X) (c : X.V.centralCharge = 24) :
    X.quiet ∨ X.ss ∨ (X.comm ∧ finrank ℂ (X.V.grading 1) = 24) := by
  by_cases quiet : X.quiet
  · exact Or.inl quiet
  right
  rcases semisimple_or_24 X.V h.2.1 h.2.2 c with ss | ⟨dim,sol⟩
  · exact Or.inl ⟨ss,quiet⟩
  · exact Or.inr ⟨abelian_of_solvable X.V h.2.1 h.2.2 c dim sol,dim⟩

#print axioms abelian_of_solvable
#print axioms current_trichotomy
#check current_trichotomy
end MonsterRoute.Canonical
