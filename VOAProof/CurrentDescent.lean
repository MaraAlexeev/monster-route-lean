import InvariantCharges

/-! Remove a current from a ground reading by twisted Jacobi.
The nonzero phase leaves room to make both ordered terms vanish. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

omit [Fintype I] in
theorem strip (pos : 0 < N) (per : g^N = 1) {b : ℤ} {u v : A}
    (hu : u ∈ V.grading 1) (hv : v ∈ V.grading b) {j} (phase : u ∈ g.twistedEigenspace N j)
    (lo : 0 < j) (hi : j < N) (m : ℤ) (neg : m < 0) (S : Submodule ℂ (I → ℂ))
    (small : ∀ i : ℕ, i ≠ 0 → Z D (b-m-i) (V.smul u (m+i) v) ∈ S) :
    Z D (b-m) (V.smul u m v) ∈ S := by
  let k := (N:ℤ)-j
  have hk : (k+j)%(N:ℤ) = 0 := by simp [k]
  have pk : 0 < k := by unfold k; omega
  let l := (b-m-1)*N-k
  have big : (b-1)*(N:ℤ) < l := by
    have t := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ -m by omega) (Int.natCast_nonneg N)
    rw [one_mul,neg_mul] at t
    unfold l k
    rw [sub_mul,sub_mul,sub_mul,one_mul]
    omega
  obtain ⟨K,cut⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let t := (K-m).toNat + 1
  let f := fun i : ℕ => cbinom ((k:ℂ)/N) i • Z D (b-m-i) (V.smul u (m+i) v)
  have eq : ∑ i ∈ Finset.range t, f i = 0 := by
    funext r
    let s := D r
    have h := s.twist.jacobi j _ phase v s.x m k l hk
    rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_sum_of_support_subset _ (s := Finset.range t)] at h
    · have e := congrArg s.read h.symm
      rw [map_sum,map_zero] at e
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      rw [map_smul]
      change cbinom ((k:ℂ)/N) i • s.read (s.twist.YM (V.smul u (m+i) v) ((b-m-i-1)*N) s.x) = _
      rw [show (b-m-(i:ℤ)-1)*N = k+l-i*N by unfold l; ring]
    · intro i h
      by_contra e
      have ge : t ≤ i := by simpa using e
      have z := cut (m+i) (by unfold t at ge; omega)
      exact h (by simp [z])
    · intro i
      by_cases e : i < 0
      · rw [cbz_apply_neg _ e,mul_zero,zero_smul]
      have nz := mul_nonneg (le_of_not_gt e) (Int.natCast_nonneg N)
      rw [above s.twist pos per hv s.low s.mem _ (by omega),
        above s.twist pos per hu s.low s.mem _ (by omega)]
      simp
  have inz : 0 ∈ Finset.range t := by simp [t]
  rw [← Finset.add_sum_erase _ _ inz] at eq
  have rest := S.sum_mem (t := (Finset.range t).erase 0) (f := f) (by
    intro i hi
    have ne := (Finset.mem_erase.mp hi).1
    exact S.smul_mem _ (small i ne))
  have first : f 0 ∈ S := (eq_neg_of_add_eq_zero_left eq).symm ▸ S.neg_mem rest
  simpa [f,cbinom] using first

#print axioms strip
end MonsterRoute.Fractional
