import ExponentialTail

/-! Both orders of the product side of Borcherds vanish after the
two exponential convolutions, with bounds independent of the input. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1400000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

def bounded (V : VertexOperatorAlgebra A) (f : Dual ℂ A) (a : ℂ) (m : ℤ) (u : A) : Prop :=
  ∀ n ≤ m, ∀ x, E a (fun i => f (V.smul u (n+i) x)) = 0

theorem mode_ends (f : Dual ℂ A) (u x : A) (n : ℤ) :
    Ends (fun i => f (V.smul u (n+i) x)) := by
  obtain ⟨N,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero u x
  exact ⟨(N-n+1).toNat,fun i l => by dsimp only; rw [h _ (by omega),map_zero]⟩

theorem left_bound (f : Dual ℂ A) (u v x : A) (r q : ℤ) :
    ∃ N : ℕ, ∀ p, ∀ j : ℕ, N ≤ j → f (Puv V u v x r p (q+j)) = 0 := by
  obtain ⟨N,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero v x
  refine ⟨(N-q+1).toNat,fun p j l => ?_⟩
  rw [Puv,finsum_eq_zero_of_forall_eq_zero (fun i => ?_),map_zero]
  rcases lt_or_ge i 0 with neg|pos
  · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
  rw [h _ (by omega),PreVertexAlgebra.smul_zero_right,smul_zero]

theorem outer {f : Dual ℂ A} {a : ℂ} {m : ℤ} {u : A}
    (h : bounded V f a m u) (v x : A) (r p q : ℤ) (l : r+p ≤ m) :
    E a (fun j => f (Puv V u v x r (p+j) q)) = 0 := by
  obtain ⟨N,t⟩ := V.toPreVertexAlgebra.smul_eventually_zero v x
  let s := Finset.Icc 0 (N-q)
  let F := fun (i : ℤ) (j : ℕ) =>
    (negOnePow i * cbz r i) * f (V.smul u (r+p-i+j) (V.smul v (q+i) x))
  have e (j : ℕ) : f (Puv V u v x r (p+j) q) = ∑ i ∈ s, F i j := by
    rw [Puv,finsum_eq_sum_of_support_subset _ (s := s) (by
      intro i hi
      rw [Function.mem_support] at hi
      rcases lt_or_ge i 0 with neg|pos
      · exact (hi (by rw [cbz_apply_neg _ neg,mul_zero,zero_smul])).elim
      exact Finset.mem_Icc.mpr ⟨pos,le_of_not_gt fun l =>
        hi (by rw [t _ (by omega),PreVertexAlgebra.smul_zero_right,smul_zero])⟩),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,show r+(p+j)-i = r+p-i+j by ring]
    rfl
  simp_rw [e]
  rw [sum a s F]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.mem_Icc.mp hi).1
  unfold F
  rw [scale,h _ (by omega),mul_zero]

theorem orders {f : Dual ℂ A} {a b : ℂ} {m n : ℤ} {u v : A}
    (h : bounded V f a m u) (k : bounded V f b n v)
    (x : A) (r p q : ℤ) (l : r+p ≤ m) (s : r+q ≤ n) :
    E a (fun i => E b (fun j => f (BR V u v x r (p+i) (q+j)))) = 0 := by
  obtain ⟨N,t⟩ := left_bound (V := V) f u v x r q
  have e (i : ℕ) : E b (fun j => f (BR V u v x r (p+i) (q+j))) =
      ∑ j ∈ Finset.range N, coeff b j * f (Puv V u v x r (p+i) (q+j)) := by
    simp_rw [← V.borcherds,BL,map_sub,map_smul,smul_eq_mul]
    rw [show (fun j : ℕ => f (Puv V u v x r (p+i) (q+j)) -
      negOnePow r * f (Pvu V u v x r (p+i) (q+j))) =
      (fun j : ℕ => f (Puv V u v x r (p+i) (q+j))) -
      negOnePow r • (fun j : ℕ => f (Puv V v u x r (q+j) (p+i))) from rfl,
      map_sub,map_smul,outer k _ _ _ _ _ s,smul_zero,sub_zero,cut b N (t _)]
  simp_rw [e]
  rw [sum a _ (fun j i => coeff b j * f (Puv V u v x r (p+i) (q+j)))]
  exact Finset.sum_eq_zero fun j _ => by rw [scale,outer h _ _ _ _ _ l,mul_zero]

#print axioms orders
end MonsterRoute.CyclicFinite
