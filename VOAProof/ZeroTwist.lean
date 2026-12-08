import ReturnWeights

/-! Regard the original adjoint action as a twist by the identity
on the same fractional grid used in all other columns. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


def padded (W : VertexOperatorAlgebra B) (n : ℕ) : B →ₗ[ℂ] ℤ → End ℂ B where
  toFun u q := if (n:ℤ) ∣ q then mode (W.Y u) (q/n) else 0
  map_add' := by
    intro u v
    funext q
    by_cases d : (n:ℤ) ∣ q
    · simp only [d,ite_true,Pi.add_apply,map_add]; rfl
    · simp [d]
  map_smul' := by
    intro c u
    funext q
    by_cases d : (n:ℤ) ∣ q
    · simp only [d,ite_true,Pi.smul_apply,map_smul,RingHom.id_apply]; rfl
    · simp [d]

theorem padded_at (pos : 0 < n) (u : B) (m : ℤ) :
    padded W n u (m*n) = mode (W.Y u) m := by
  change (if (n:ℤ) ∣ m*n then mode (W.Y u) (m*n/n) else 0) = _
  rw [ite_eq_left (dvd_mul_left _ _),Int.mul_ediv_cancel _ (by omega)]

theorem padded_off (u : B) {m : ℤ} (off : ¬ (n:ℤ) ∣ m) : padded W n u m = 0 :=
  ite_eq_right off

theorem trivial_phase (pos : 0 < n) {j : ℕ} {u}
    (hu : u ∈ (z^0).twistedEigenspace n j) (nu : u ≠ 0) : (n:ℤ) ∣ (j:ℤ) := by
  rw [← phase_eq,mem,pow_zero] at hu
  have eq : (Fractional.root n^j) = 1 :=
    smul_left_injective ℂ nu (hu.symm.trans (one_smul ℂ u).symm)
  exact_mod_cast (Fractional.primitive pos).dvd_of_pow_eq_one j eq

def zeroTwist (z : Aut W) (pos : 0 < n) : TwistedModule (z^0) n B where
  YM := padded W n
  vacuum_YM := by
    intro k
    by_cases d : (n:ℤ) ∣ k
    · obtain ⟨m,rfl⟩ := d
      rw [mul_comm (n:ℤ),padded_at pos]
      have e : m*n = -(n:ℤ) ↔ m = -1 := by
        rw [← neg_one_mul (n:ℤ),mul_left_inj' (by omega : (n:ℤ) ≠ 0)]
      simp only [e]
      split <;> ext x <;> change W.smul W.vacuum m x = _ <;> simp_all
    · rw [padded_off _ d,ite_eq_right (fun e => d (by rw [e]; simp))]
  truncation := by
    intro u x
    obtain ⟨m,hm⟩ := W.toPreVertexAlgebra.smul_eventually_zero u x
    refine ⟨m*n,fun k hk => ?_⟩
    by_cases d : (n:ℤ) ∣ k
    · obtain ⟨q,rfl⟩ := d
      rw [mul_comm (n:ℤ),padded_at pos]
      rw [mul_comm (n:ℤ)] at hk
      exact hm q (le_of_mul_le_mul_right hk (by omega))
    · rw [padded_off _ d,LinearMap.zero_apply]
  support := by
    intro j u hu k off
    by_cases nu : u = 0
    · rw [nu,map_zero]; rfl
    exact padded_off _ (fun d => off (Int.emod_eq_zero_of_dvd (dvd_add d (trivial_phase pos hu nu))))
  jacobi := by
    intro j u hu v x l k q ph
    by_cases nu : u = 0
    · subst u
      simp
    have dk : (n:ℤ) ∣ k := by
      simpa using dvd_sub (Int.dvd_of_emod_eq_zero ph) (trivial_phase pos hu nu)
    obtain ⟨p,rfl⟩ := dk
    rw [mul_comm (n:ℤ)]
    have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    by_cases dq : (n:ℤ) ∣ q
    · obtain ⟨t,rfl⟩ := dq
      rw [mul_comm (n:ℤ) t,show ((p*(n:ℤ):ℤ):ℂ)/n = p by push_cast; field_simp]
      refine Eq.trans ?_ ((W.jacobi u v x l p t).trans ?_)
      · apply finsum_congr
        intro i
        simp only [← add_mul,← sub_mul,padded_at pos]
        rfl
      · symm
        apply VOA.FieldCombinatorics.finsum_nat_to_int
        · intro i hi
          rw [cbz_apply_neg _ hi,zero_smul]
        · intro i
          rw [cbz_apply_nonneg _ (by positivity),Int.toNat_natCast,← add_mul,← sub_mul,padded_at pos]
          rfl
    · have miss (a i : ℤ) : ¬ (n:ℤ) ∣ a*n+q-i*n := by
        intro h
        exact dq (by simpa using dvd_sub (dvd_add h (dvd_mul_left (n:ℤ) i)) (dvd_mul_left (n:ℤ) a))
      have miss' (i : ℤ) : ¬ (n:ℤ) ∣ q+i*n := fun h =>
        dq (by simpa using dvd_sub h (dvd_mul_left (n:ℤ) i))
      rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_zero_of_forall_eq_zero]
      · intro i
        rw [padded_off _ (miss _ _),LinearMap.zero_apply,smul_zero]
      · intro i
        rw [padded_off _ (miss' _),padded_off _ (miss _ _),LinearMap.zero_apply,
          LinearMap.zero_apply,map_zero,smul_zero,sub_self,smul_zero]
  weight := adjWeight W
  isInternal := (adjointModule W).isInternal
  L0_weight := by
    intro h x hx
    have a := padded_at (W := W) pos W.conformalVector 1
    rw [one_mul] at a
    rw [a]
    exact (adjointModule W).L0_weight h x hx
  finrank := (adjointModule W).finrank
  boundedBelow := (adjointModule W).boundedBelow

#print axioms zeroTwist
end MonsterRoute.PowerSectors.Desc
end
