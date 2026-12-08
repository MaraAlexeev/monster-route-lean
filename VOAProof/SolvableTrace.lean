import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A commutator in a solvable complex Lie algebra pairs to zero in
every finite-dimensional trace form. Descend through a common weight
space. Cyclicity compares traces on the module and its quotient. -/
namespace MonsterRoute.Canonical
open Module LieModule
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]

theorem solvable_trace (x y z : L) (M : Type) [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [LieRingModule L M] [LieModule ℂ L M] :
    LinearMap.trace ℂ M ((toEnd ℂ L M x).comp (toEnd ℂ L M ⁅y,z⁆)) = 0 := by
  suffices ∀ n : ℕ, ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [LieRingModule L U] [LieModule ℂ L U], finrank ℂ U ≤ n →
      LinearMap.trace ℂ U ((toEnd ℂ L U x).comp (toEnd ℂ L U ⁅y,z⁆)) = 0 from
    this _ M le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ _ _ bound
    rcases subsingleton_or_nontrivial U with small | large
    · rw [Subsingleton.elim ((toEnd ℂ L U x).comp (toEnd ℂ L U ⁅y,z⁆)) 0,map_zero]
    obtain ⟨χ,non⟩ := exists_nontrivial_weightSpace_of_isSolvable (k := ℂ) (L := L) (V := U)
    let N := weightSpace U χ
    let P := N.toSubmodule
    let F := (toEnd ℂ L U x).comp (toEnd ℂ L U ⁅y,z⁆)
    have ker : P ≤ LinearMap.ker F := by
      intro u hu
      have e := (mem_weightSpace χ u).mp hu
      change ⁅x,⁅⁅y,z⁆,u⁆⁆ = 0
      rw [lie_lie,e z,e y,lie_smul,lie_smul,e y,e z,smul_comm (χ z),sub_self,lie_zero]
    let g := P.liftQ F ker
    have lower : finrank ℂ (U ⧸ N) < n := by
      have hp : 0 < finrank ℂ P := finrank_pos
      change finrank ℂ (U ⧸ P) < n
      have := P.finrank_quotient_add_finrank
      omega
    have t := ih _ lower (U ⧸ N) le_rfl
    have eq : P.mkQ.comp g =
        (toEnd ℂ L (U ⧸ N) x).comp (toEnd ℂ L (U ⧸ N) ⁅y,z⁆) := by
      apply LinearMap.ext
      intro q
      obtain ⟨u,rfl⟩ := P.mkQ_surjective q
      rfl
    change LinearMap.trace ℂ U (g.comp P.mkQ) = 0
    rw [LinearMap.trace_comp_comm',eq]
    exact t

#print axioms solvable_trace
end MonsterRoute.Canonical
