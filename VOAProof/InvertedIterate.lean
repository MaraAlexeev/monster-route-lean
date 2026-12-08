import InvertedSimplex

/-! The binomial coefficient from twisted Jacobi has arbitrary
complex upper argument. Inversion subtracts it from the weight shift. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

theorem change_iterate (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (s : ℤ) (D : ℕ) (lt : p+q-s-1 < D) (x : ℂ) (R : ℕ → A →ₗ[ℂ] M) :
    (∑ i ∈ range D, (cbinom x i * (-1:ℂ)^i) •
      ∑ t ∈ range D, R (i+t) (H V t (V.smul u (s+i) v))) =
      ∑ a ∈ range D, ∑ b ∈ range D, ∑ r ∈ range D,
        cbinom (2*p-s-2-a-x) r •
          R (a+b+r) (V.smul (H V a u) (s+r) (H V b v)) := by
  simp_rw [fun i : ℕ => spread hu hv (s+i) D (by omega) (fun t => R (i+t)),smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let F := fun r : ℕ => R (a+b+r) (V.smul (H V a u) (s+r) (H V b v))
  have stop (r : ℕ) (hr : D ≤ r) : F r = 0 := by
    unfold F
    rw [collision_zero hu hv _ _ _ (by omega),map_zero]
  rw [← PowerSectors.Desc.reverse_sum x (2*p-s-2-a-x) F D stop]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold F
  rw [show i+(a+b+r) = a+b+(i+r) by omega,Nat.cast_add,
    show s+(i:ℤ)+r = s+((i:ℤ)+r) by ring]
  simp only [smul_smul,Int.cast_add,Int.cast_natCast]
  congr 1
  rw [show (2*(p:ℂ)-(s+i)-2-a) = x+(2*p-s-2-a-x)-i by ring]
  ring

#print axioms change_iterate
end MonsterRoute.Opposite
end
