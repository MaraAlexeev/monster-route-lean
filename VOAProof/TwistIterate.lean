import TwistWeights

/-! A finite triangular form of twisted associativity. The cutoffs
are explicit so the same relation can be used on several vectors in
different modules at once. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)

def coeff (l : ℤ) (i : ℕ) := negOnePow (i:ℤ) * cbz l i

theorem finite_iterate {j u} (hu : u ∈ g.twistedEigenspace 2 j)
    (v : A) (x : M) (l k q : ℤ) (hk : (k+j)%2 = 0) (D : ℕ)
    (cutU : ∀ n, k ≤ n → T.YM u n x = 0)
    (cutV : ∀ i : ℕ, D+1 ≤ i → T.YM v (q+i*2) x = 0)
    (cutP : ∀ i : ℕ, D+1 ≤ i → V.smul u (l+i) v = 0) :
    T.YM u (l*2+k) (T.YM v q x) =
      (∑ i ∈ Finset.range (D+1), cbinom ((k:ℂ)/2) i •
        T.YM (V.smul u (l+i) v) (k+q-i*2) x) -
      ∑ i ∈ Finset.range D, coeff l (i+1) •
        T.YM u (l*2+k-(↑(i+1:ℕ):ℤ)*2) (T.YM v (q+(↑(i+1:ℕ):ℤ)*2) x) := by
  classical
  let s := Finset.range (D+1)
  have t := T.jacobi j u hu v x l k q (by simpa using hk)
  norm_num only [Nat.cast_ofNat] at t
  rw [finsum_eq_sum_of_support_subset _ (s := s.image (fun i : ℕ => (i:ℤ))),
    finsum_eq_sum_of_support_subset _ (s := s)] at t
  · rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)] at t
    have van (i : ℕ) : T.YM u (k+i*2) x = 0 := cutU _ (by omega)
    simp only [van,map_zero,smul_zero,sub_zero] at t
    unfold s at t
    rw [Finset.sum_range_succ'] at t
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero,cbz_zero,
      show negOnePow 0 = 1 by simp [negOnePow],one_mul,one_smul] at t
    exact eq_sub_of_add_eq ((add_comm _ _).trans t)
  · intro i hi
    by_contra no
    have e := cutP i (by simpa [s] using no)
    exact hi (by simp [e])
  · intro i hi
    by_cases a : i < 0
    · exact (hi (by dsimp only; rw [cbz_apply_neg _ a,mul_zero,zero_smul])).elim
    refine Finset.mem_image.mpr ⟨i.toNat,?_,by omega⟩
    by_contra no
    have e := cutV i.toNat (by simpa [s] using no)
    rw [Int.toNat_of_nonneg (by omega)] at e
    exact hi (by dsimp only; rw [e,cutU _ (by omega),map_zero,map_zero,smul_zero,sub_zero,smul_zero])

#print axioms finite_iterate
end MonsterRoute.Twist
