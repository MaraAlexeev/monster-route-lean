import InvertedCollision

/-! The finite simplex of powers can be summed in the order of the
two descendants and the extra collision order. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

omit [Module ℂ M] in
theorem simplex (D : ℕ) (F : ℕ → ℕ → ℕ → M)
    (z : ∀ a b r, D ≤ a+b+r → F a b r = 0) :
    (∑ t ∈ range D, ∑ d ∈ range (t+1), ∑ a ∈ range (d+1), F a (t-d) (d-a)) =
      ∑ a ∈ range D, ∑ b ∈ range D, ∑ r ∈ range D, F a b r := by
  rw [triangle D (fun d b => ∑ a ∈ range (d+1), F a b (d-a)) (by
    intro d b h
    refine sum_eq_zero fun a ha => z a _ _ ?_
    rw [mem_range] at ha
    omega),sum_comm, sum_comm (f := fun a b => ∑ r ∈ range D, F a b r)]
  exact sum_congr rfl fun b _ => triangle D (fun a r => F a b r) (fun a r h => z a b r (by omega))

theorem spread (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (s : ℤ) (D : ℕ) (lt : p+q-s-1 < D) (R : ℕ → A →ₗ[ℂ] M) :
    (∑ t ∈ range D, R t (H V t (V.smul u s v))) =
      ∑ a ∈ range D, ∑ b ∈ range D, ∑ r ∈ range D,
        cbinom (2*p-s-2-a) r • R (a+b+r) (V.smul (H V a u) (s+r) (H V b v)) := by
  let F := fun a b r : ℕ => cbinom (2*p-s-2-a) r •
    R (a+b+r) (V.smul (H V a u) (s+r) (H V b v))
  have z (a b r : ℕ) (h : D ≤ a+b+r) : F a b r = 0 := by
    unfold F
    rw [collision_zero hu hv _ _ _ (by omega),map_zero,smul_zero]
  rw [← simplex D F z]
  refine sum_congr rfl fun t _ => ?_
  rw [collision hu,map_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at hd ha
  unfold F
  rw [map_smul,show a+(t-d)+(d-a) = t by omega]

#print axioms spread
end MonsterRoute.Opposite
end
