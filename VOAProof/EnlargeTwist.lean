import TwistDenominator

/-! Increase a denominator by zero insertion. This permits a direct
comparison of fixed modes in two twists whose displayed periods differ. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N n d : ℕ}
    (T : TwistedModule g n M) (pn : 0 < n) (pd : 0 < d) (eq : N = d*n) (per : g^n=1)

include pn pd eq per in
theorem divides_label {u : A} {j} (h : u ∈ g.twistedEigenspace N j) (nz : u ≠ 0) : d ∣ j := by
  rw [← phase_eq] at h
  have t := power h n
  rw [per,Aut.one_apply] at t
  have p : (root N)^(j*n) = 1 := by
    rw [pow_mul]
    exact smul_left_injective ℂ nz (t.symm.trans (one_smul ℂ u).symm)
  have l := (primitive (by rw [eq];exact mul_pos pd pn : 0 < N)).dvd_of_pow_eq_one _ p
  rw [eq] at l
  exact (mul_dvd_mul_iff_right pn.ne').mp l

def padded (d : ℕ) : A →ₗ[ℂ] ℤ → End ℂ M where
  toFun u k := if (d:ℤ) ∣ k then T.YM u (k/d) else 0
  map_add' u v := by funext k;rw [map_add];by_cases h : (d:ℤ) ∣ k <;> simp [h]
  map_smul' b u := by funext k;rw [map_smul];by_cases h : (d:ℤ) ∣ k <;> simp [h]

include pd in
theorem padded_on (u : A) (k : ℤ) : padded T d u (d*k) = T.YM u k := by
  change (if (d:ℤ) ∣ d*k then T.YM u (d*k/d) else 0) = _
  rw [ite_eq_left (dvd_mul_right ..),Int.mul_ediv_cancel_left _ (by omega)]

theorem padded_off (u : A) {k : ℤ} (h : ¬ (d:ℤ) ∣ k) : padded T d u k = 0 := ite_eq_right h

def enlarge : TwistedModule g N M where
  YM := padded T d
  vacuum_YM := by
    intro k
    by_cases h : (d:ℤ) ∣ k
    · obtain ⟨i,rfl⟩ := h
      rw [padded_on T pd,T.vacuum_YM,eq,Nat.cast_mul,← mul_neg]
      simp only [mul_right_inj' (by omega : (d:ℤ) ≠ 0)]
    · have ne : k ≠ -(N:ℤ) := fun e => h (by rw [e,eq,Nat.cast_mul,dvd_neg];exact dvd_mul_right ..)
      rw [padded_off T _ h,ite_eq_right ne]
  truncation := by
    intro u x
    obtain ⟨m,t⟩ := T.truncation u x
    refine ⟨d*m,fun k hk => ?_⟩
    by_cases h : (d:ℤ) ∣ k
    · obtain ⟨i,rfl⟩ := h
      rw [padded_on T pd,t i ((mul_le_mul_iff_right₀ (by omega : (0:ℤ)<d)).mp hk)]
    rw [padded_off T _ h,LinearMap.zero_apply]
  support := by
    intro j u hu k hk
    by_cases nz : u = 0
    · rw [nz,map_zero];rfl
    obtain ⟨i,rfl⟩ := divides_label pn pd eq per hu nz
    rw [← enlarge_phase pn pd eq] at hu
    by_cases h : (d:ℤ) ∣ k
    · obtain ⟨l,rfl⟩ := h
      rw [padded_on T pd]
      exact T.support _ _ hu _ (mt (enlarge_index pd eq i l).mpr hk)
    exact padded_off T _ h
  jacobi := by
    intro j u hu v x l k m hk
    by_cases nz : u = 0
    · simp [nz]
    obtain ⟨i,rfl⟩ := divides_label pn pd eq per hu nz
    rw [← enlarge_phase pn pd eq] at hu
    have dv : (d:ℤ) ∣ k := by
      rw [← Int.dvd_iff_emod_eq_zero,eq,Nat.cast_mul,Nat.cast_mul] at hk
      exact (dvd_add_left (dvd_mul_right (d:ℤ) (i:ℤ))).mp (dvd_trans (dvd_mul_right _ _) hk)
    obtain ⟨r,rfl⟩ := dv
    by_cases h : (d:ℤ) ∣ m
    · obtain ⟨s,rfl⟩ := h
      have hn : (n:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
      have hd : (d:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
      have z : (((d:ℤ)*r:ℤ):ℂ)/N = (r:ℂ)/n := by rw [eq];push_cast;field_simp
      have a (k t : ℤ) : l*N + d*k - t*N = d*(l*n+k-t*n) := by rw [eq,Nat.cast_mul];ring
      have b (k t : ℤ) : d*k + t*N = d*(k+t*n) := by rw [eq,Nat.cast_mul];ring
      have e (t : ℤ) : (d:ℤ)*r+d*s-t*N = d*(r+s-t*n) := by rw [eq,Nat.cast_mul];ring
      simp only [z,a,b,e,padded_on T pd]
      exact T.jacobi i u hu v x l r s ((enlarge_index pd eq i r).mp hk)
    have q : (d:ℤ) ∣ N := by rw [eq,Nat.cast_mul];exact dvd_mul_right ..
    have b (t : ℤ) : ¬ (d:ℤ) ∣ m+t*N :=
      mt (dvd_add_left (dvd_mul_of_dvd_right q t)).mp h
    have a (k t : ℤ) (dv : (d:ℤ) ∣ k) : ¬ (d:ℤ) ∣ k+m-t*N := by
      rw [dvd_sub_left (dvd_mul_of_dvd_right q t),dvd_add_right dv]
      exact h
    simp only [padded_off T v (b _),padded_off T v (a _ _ (dvd_mul_of_dvd_right q l)),
      padded_off T _ (a _ _ (dvd_mul_right _ r)),LinearMap.zero_apply,map_zero,
      smul_zero,sub_self,finsum_zero]
  weight := T.weight
  isInternal := T.isInternal
  L0_weight := by
    intro a x hx
    rw [eq,Nat.cast_mul,padded_on T pd]
    exact T.L0_weight _ _ hx
  finrank := T.finrank
  boundedBelow := T.boundedBelow

#print axioms enlarge
end MonsterRoute.Fractional
