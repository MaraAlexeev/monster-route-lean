import BoundedPair
import SlideResidue

/-! Reconstruct a double coefficient from the ordered identity alone.
The total numerator is preserved throughout the recursion, so the
identity is only required along one diagonal. -/
noncomputable section
namespace MonsterRoute.Fractional.Recovery
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Jet
set_option maxHeartbeats 1700000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {W : VertexOperatorAlgebra B} {n : ℕ}

theorem recover_diagonal (pos : 0 < n)
    (R : B → ℤ → A) (Y : ℤ → ℤ → A) (u v : B) (a K b total : ℤ)
    (stop : ∀ i ≥ a, ∀ k, R (W.smul u i v) k = 0)
    (cut : ∀ m q, b ≤ q → Y m q = 0)
    (law : ∀ l q : ℤ, l*n+K+q = total →
      J l (-1) (fun i => Y (l*n+K-i*n) (q+i*n)) =
      J ((K:ℂ)/n) 1 (fun i => R (W.smul u (l+i) v) (K+q-i*n)))
    (d : ℕ) (l q : ℤ) (sum : l*n+K+q = total) (large : b ≤ q+d) :
    expand W n R u v a K b d l q = Y (l*n+K) q := by
  have ge (i : ℕ) : (i:ℤ) ≤ i*n := le_mul_of_one_le_right (by omega) (by omega)
  induction d generalizing l q with
  | zero => rw [expand,cut _ _ (by omega)]
  | succ d ih =>
    rw [expand]
    split
    · rename_i h
      rw [cut _ _ h]
    have h := law l q sum
    rw [box _ _ _ (width a b l q+1) (fun i hi => cut _ _
          (by have := ge i;unfold width at hi;omega)),
        box _ _ _ (width a b l q+1) (fun i hi => stop _
          (by unfold width at hi;omega) _),sum_range_succ'] at h
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero,cbinom_zero,pow_zero,mul_one,
      one_smul,one_pow] at h
    rw [← h,add_comm,add_sub_assoc]
    suffices eq : (∑ i ∈ range (width a b l q), (cbinom (l:ℂ) (i+1)*(-1)^ (i+1)) •
        Y (l*n+K-((i+1:ℕ):ℤ)*n) (q+((i+1:ℕ):ℤ)*n)) =
        ∑ i ∈ range (width a b l q), coeff l (i+1) •
          expand W n R u v a K b d (l-((i+1:ℕ):ℤ)) (q+((i+1:ℕ):ℤ)*n) by
      rw [eq,sub_self,add_zero]
    apply sum_congr rfl
    intro i _
    rw [ih _ _ (by linear_combination sum) (by have := ge (i+1);omega),
      show (l-((i+1:ℕ):ℤ))*n+K = l*n+K-((i+1:ℕ):ℤ)*n by ring,
      coeff,negOnePow_natCast,cbz_natCast,mul_comm (cbinom _ _)]

#print axioms recover_diagonal
end MonsterRoute.Fractional.Recovery
end
