import FuseJets

/-! Restore the two original fractional powers after taking both
residues. This puts the three collision orders on one common grid. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


theorem finish_outer (l α β : ℂ) (F : ℕ → ℕ → M) {d : ℕ} (cut : Boxed d F) :
    J l (-1) (fun p => J α 1 (fun r => J β 1 (fun q => F (p+r) (r+q)))) =
      J α 1 (fun r => J β 1 (fun q => J l (-1) (fun p => F (p+r) (r+q)))) := by
  rw [swap l (-1) α 1 (F := fun p r => J β 1 (fun q => F (p+r) (r+q))) (d := d)
    (fun p r h => by simp only [show ∀ q, F (p+r) (r+q) = 0 from fun _ => cut _ _ (by omega),zero])]
  exact congr fun r => swap _ _ _ _ (F := fun p q => F (p+r) (r+q))
    (d := d) (fun p q h => cut _ _ (by omega))

theorem finish_inner (A α β : ℂ) (F : ℕ → ℕ → M) {d : ℕ} (cut : Boxed d F) :
    J A 1 (fun p => J α 1 (fun r => J (α+β-r) 1 (fun q => F (p+r) (r+q)))) =
      J α 1 (fun i => J β 1 (fun j => J (A+i) 1 (fun t => F t (i+j)))) := by
  trans J α 1 (fun i => J (A+i) 1 (fun t => J β 1 (fun j => F t (i+j))))
  · rw [up α A 1 1 (F := fun i t => J β 1 (fun j => F t (i+j))) (d := d)
      (fun i t h => by simp only [show ∀ j, F t (i+j) = 0 from fun _ => cut _ _ (by omega),zero]),
      one_mul,swap A 1 α 1
        (F := fun p r => J (α+β-r) 1 (fun q => F (p+r) (r+q))) (d := d)
        (fun p r h => by simp only [show ∀ q, F (p+r) (r+q) = 0 from fun _ => cut _ _ (by omega),zero])]
    refine congr fun r => ?_
    rw [swap (α-r) 1 A 1
      (F := fun b p => J β 1 (fun j => F (r+p) (r+b+j))) (d := d)
      (fun b p h => by simp only [show ∀ j, F (r+p) (r+b+j) = 0 from fun _ => cut _ _ (by omega),zero])]
    refine congr fun p => ?_
    rw [show α+β-r = α-r+β by ring,split _ _ _ _ d (fun q h => cut _ _ (by omega)),add_comm p r]
    simp only [add_assoc]
  exact congr fun i => swap _ _ _ _ (F := fun t j => F t (i+j))
    (d := d) (fun t j h => cut _ _ (by omega))

#print axioms finish_outer
#print axioms finish_inner
end MonsterRoute.Fractional.Jet
end
