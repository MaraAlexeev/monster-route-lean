import CoefficientRoute

/-! If a subspace contains every ordered two-field value, it contains
every iterated value. Support lets us project the first state to
each phase without changing the hypothesis. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

theorem phase_iterate (pos : 0 < N) {j u} (hu : u ∈ g.twistedEigenspace N j)
    (v : A) (x : P) (S : Submodule ℂ P)
    (h : ∀ p q, op D u p (op D v q x) ∈ S) (l n : ℤ) :
    op D (V.smul u l v) n x ∈ S := by
  obtain ⟨b,hb⟩ := cut D x u
  obtain ⟨d,hd⟩ := cut D x v
  obtain ⟨r,hr⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  have ge (i : ℕ) : (i:ℤ) ≤ i*(N:ℤ) := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ N by omega) (Int.natCast_nonneg i)
  let k := ((b+j).toNat:ℤ)*N-j
  have hk : (k+j)%(N:ℤ) = 0 := by simp [k]
  have big : b ≤ k := by have := ge (b+j).toNat; unfold k; omega
  induction l using WellFounded.induction (measure fun i : ℤ => (r-i).toNat).wf generalizing n with
  | h l ih =>
    by_cases hi : r ≤ l
    · rw [hr l hi]
      have t : op D 0 n x = 0 := by funext i; simp [op]
      rw [t]; exact S.zero_mem
    let q := n-k
    let K := (d-q).toNat + (r-l).toNat
    have t : op D u (l*N+k) (op D v q x) =
        (∑ i ∈ Finset.range (K+1), cbinom ((k:ℂ)/N) i •
          op D (V.smul u (l+i) v) (k+q-i*N) x) -
        ∑ i ∈ Finset.range K, coeff l (i+1) •
          op D u (l*N+k-(↑(i+1:ℕ):ℤ)*N) (op D v (q+(↑(i+1:ℕ):ℤ)*N) x) := by
      funext a
      simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
      exact finite_iterate (D a).twist hu v (x a) l k q hk K
        (fun n hn => congrFun (hb n (big.trans hn)) a)
        (fun i hi => congrFun (hd _ (by have := ge i; dsimp [K] at hi; omega)) a)
        (fun i hi => hr _ (by dsimp [K] at hi; omega))
    rw [Finset.sum_range_succ',add_comm _ (cbinom _ 0 • _)] at t
    have z := S.sub_mem (S.add_mem (h (l*N+k) q) (S.sum_mem
      (t := Finset.range K) (fun i _ => S.smul_mem (coeff l (i+1))
        (h (l*N+k-(↑(i+1:ℕ):ℤ)*N) (q+(↑(i+1:ℕ):ℤ)*N)))))
      (S.sum_mem (t := Finset.range K) (fun i _ => S.smul_mem (cbinom ((k:ℂ)/N) (i+1))
        (ih (l+↑(i+1:ℕ)) (show (r-(l+↑(i+1:ℕ))).toNat < (r-l).toNat by omega)
          (k+q-(↑(i+1:ℕ):ℤ)*N))))
    rw [t,sub_add_cancel,add_sub_cancel_right] at z
    simpa [cbinom,q] using z

theorem iterate (pos : 0 < N) (per : g^N = 1) (u v : A) (x : P) (S : Submodule ℂ P)
    (h : ∀ p q, op D u p (op D v q x) ∈ S) (l n : ℤ) :
    op D (V.smul u l v) n x ∈ S := by
  let b := fun i => avg g N (root N ^ i) u
  have ph (i) : b i ∈ g.twistedEigenspace N i := by
    rw [← phase_eq]
    exact avg_mem per (pow_ne_zero _ ((primitive pos).ne_zero pos.ne'))
      (by rw [← pow_mul,mul_comm,pow_mul,(primitive pos).pow_eq_one,one_pow]) u
  have sum : ∑ i ∈ Finset.range N, b i = u := resolution pos u
  change stateMap D n x (V.smul u l v) ∈ S
  rw [← sum,LatGen.smul_sum_left,map_sum]
  refine S.sum_mem fun i hi => phase_iterate D pos (ph i) v x S (fun p q => ?_) l n
  have kill (j : ℕ) (bad : (p+j)%(N:ℤ) ≠ 0) : stateMap D p (op D v q x) (b j) = 0 := by
    funext a
    exact LinearMap.congr_fun ((D a).twist.support j _ (ph j) p bad) _
  by_cases good : (p+i)%(N:ℤ) = 0
  · have t : stateMap D p (op D v q x) u ∈ S := h p q
    rw [← sum,map_sum,Finset.sum_eq_single_of_mem i hi] at t
    · exact t
    · intro j hj ne
      apply kill
      intro e
      have m : ((j:ℤ)-i)%(N:ℤ) = 0 := by
        rw [show (j:ℤ)-i = (p+j)-(p+i) by ring,Int.sub_emod,e,good]; simp
      obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero m
      have a := Finset.mem_range.mp hi
      have c := Finset.mem_range.mp hj
      have pn : (0:ℤ) < N := by omega
      rcases lt_trichotomy k 0 with neg|rfl|gt
      · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) pn.le
        rw [mul_neg_one] at this; omega
      · rw [mul_zero] at hk; omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) pn.le
        rw [mul_one] at this; omega
  · exact (show stateMap D p (op D v q x) (b i) ∈ S by rw [kill i good]; exact S.zero_mem)

#print axioms iterate
end MonsterRoute.Fractional
