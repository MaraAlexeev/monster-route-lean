import FinishJets

/-! Exchange three finite expansions with independent cutoffs. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


theorem flip_three (a b c : ℂ) (F : ℕ → ℕ → ℕ → M) {d : ℕ}
    (cut : ∀ i j k, d ≤ i ∨ d ≤ j ∨ d ≤ k → F i j k = 0) :
    J a (-1) (fun i => J b (-1) (fun j => J c (-1) (F i j))) =
      J c (-1) (fun k => J b (-1) (fun j => J a (-1) (fun i => F i j k))) := by
  rw [swap a (-1) b (-1) (F := fun i j => J c (-1) (F i j)) (d := d)
    (fun i j h => by dsimp only; rw [show F i j = fun _ => 0 from funext (fun k => cut i j k (by tauto)),zero]),
    ← swap b (-1) c (-1) (F := fun j k => J a (-1) (fun i => F i j k)) (d := d)
    (fun j k h => by dsimp only; rw [show (fun i => F i j k) = fun _ => 0 from funext (fun i => cut i j k (by tauto)),zero])]
  exact congr fun j => swap _ _ _ _ (F := fun i k => F i j k)
    (d := d) (fun i k h => cut i j k (by tauto))

#print axioms flip_three
end MonsterRoute.Fractional.Jet
end
