import TaylorJets

/-! Move an expansion centre through a second Taylor series.
A positive shift selects powers already present in i.
A negative shift interchanges the two choices from x. -/
noncomputable section
namespace MonsterRoute.Fractional.Jet
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


theorem up (x y s t : ℂ) {F : ℕ → ℕ → M} {d : ℕ} (cut : Boxed d F) :
    J x s (fun i => J (y+i) t (F i)) =
      J x (s*t) (fun p => J (x-p) s (fun r => J y t (fun q => F (p+r) (p+q)))) := by
  rw [← select x s t (fun i p => J y t (fun q => F i (p+q))) d
    (fun i hi p => by simp only [fun j => cut i j (.inl hi),zero])]
  refine congr fun i => ?_
  rw [add_comm y,split _ _ _ _ d (fun j hj => cut i j (.inr hj))]

theorem trade (x s t : ℂ) {F : ℕ → ℕ → M} {d : ℕ} (cut : Boxed d F) :
    J x s (fun i => J (x-i) t (F i)) =
      J x t (fun p => J (x-p) s (fun i => F i p)) := by
  have square (u v : ℂ) (G : ℕ → ℕ → M) (h : Boxed d G) :
      J x u (fun i => J (x-i) v (G i)) =
        ∑ i ∈ range d, ∑ j ∈ range d,
          (cbinom x i * cbinom (x-i) j * u^i * v^j) • G i j := by
    rw [box _ _ _ d (fun i hi => by
      rw [show G i = fun _ => 0 from funext (fun j => h i j (.inl hi)),zero])]
    refine sum_congr rfl fun i _ => ?_
    rw [box _ _ _ d (fun j hj => h i j (.inr hj)),smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    ring
  rw [square s t F cut,square t s (fun p i => F i p) (fun p i h => cut i p h.symm),sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
  rw [cbinom_mul_cbinom_sub x i p]
  rw [mul_right_comm _ (s^i)]

theorem down (x y s t : ℂ) {F : ℕ → ℕ → M} {d : ℕ} (cut : Boxed d F) :
    J x s (fun i => J (x-i+y) t (F i)) =
      J x t (fun p => J (x-p) s (fun i => J y t (fun q => F i (p+q)))) := by
  trans J x s (fun i => J (x-i) t (fun p => J y t (fun q => F i (p+q))))
  · exact congr fun i => split _ _ _ _ d (fun j hj => cut i j (.inr hj))
  refine trade x s t (F := fun i p => J y t (fun q => F i (p+q))) (d := d) ?_
  intro i p h
  simp only [show ∀ q, F i (p+q) = 0 from fun q => cut i _ (by omega),zero]

#print axioms up
#print axioms down
end MonsterRoute.Fractional.Jet
end
