import CyclicDescent
import QuietWindow

/-! Choose the neutral target bound on Leech itself. It applies before
a quiet move has been chosen, and works for every compatible mixed
realization with the indicated period. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module ModuleVacuum
set_option maxHeartbeats 1950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {g h : Aut leechVOA} {n : ℕ} [NeZero n]

theorem old_strong (per : (g*h)^(2*n) = 1) : StronglyFinite (fixedTheory (g*h)) :=
  CyclicFinite.strong_copy (Reflection.original _) leech_good.2.1.toStronglyFinite
    (NeZero.pos (2*n)) per

theorem leech_window (per : (g*h)^(2*n) = 1) (half : (g*h)^n = h)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    ∃ b : ℕ, (∀ d : ℤ, b ≤ d → (fixedTheory (g*h)).grading d ≤ O₂ (fixedTheory (g*h))) ∧
      Window g h n b := by
  obtain ⟨b,cut⟩ := exists_grading_le_O₂ _ (old_strong per).c2Cofinite
  refine ⟨b,cut,?_⟩
  intro A _ _ T v U C D E B r
  obtain ⟨R⟩ := r
  let P := B.placement R
  obtain ⟨Q,inv,_,unit⟩ := DoubleCover.normalized_of_self R.cycle.live (P.self half neg)
  exact (B.realized R).window inv (B.fixed_j R) (R.cycle.line R.stress P.stress) (Placement.root n)
    P.project_grade rfl unit P.j (fun x => (P.copy.range x).mp) cut

#print axioms old_strong
#print axioms leech_window
end MonsterRoute.Canonical.Quartic
