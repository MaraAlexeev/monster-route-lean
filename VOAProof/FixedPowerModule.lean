import ThreePoint
import VOA.Core.FieldCombinatorics

/-! Restrict a power twist to the common fixed algebra. Keeping the
second numerator arbitrary also gives the horizontal intertwining
identity on every fractional progression. -/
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


local notation "U" => orbifoldVOA (Subgroup.zpowers g)
local notation "Y" => s.twist.YM

theorem fixed_jacobi (pos : 0 < n) (u : (orbifold (Subgroup.zpowers g)).carrier) (v : A) (x : s.carrier) (l p q : ℤ) :
    (∑ᶠ j : ℤ, (negOnePow j * cbz l j) •
      (Y u.val ((l+p-j)*n) (Y v (q+j*n) x) -
        negOnePow l • Y v (l*n+q-j*n) (Y u.val ((p+j)*n) x))) =
      ∑ᶠ j : ℤ, cbz p j • Y (V.smul u.val (l+j) v) (p*n+q-j*n) x := by
  have fu : g u.val = u.val := u.property g (Subgroup.mem_zpowers g)
  have ph : u.val ∈ (g^i).twistedEigenspace n 0 := by
    rw [← phase_eq,pow_zero,fixed,power (fixed.mpr fu),one_pow,one_smul]
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq := s.twist.jacobi 0 _ ph v x l (p*n) q (by simp)
  rw [show ((p*(n:ℤ):ℤ):ℂ)/(n:ℂ) = p by push_cast; field_simp] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply finsum_congr
    intro j
    rw [sub_mul,add_mul,add_mul]
  · apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro j neg
      rw [cbz_apply_neg _ neg,zero_smul]
    · intro j
      rw [cbz_apply_nonneg _ (by positivity),Int.toNat_natCast]
      rfl

def restrictedY (s : Sample (g^i) n) : (orbifold (Subgroup.zpowers g)).carrier →ₗ[ℂ] FormalDist (End ℂ s.carrier) where
  toFun u j := s.twist.YM u.val ((-j-1)*n)
  map_add' := by intro u v; funext j; simp; rfl
  map_smul' := by intro c u; funext j; simp; rfl

theorem restricted_mode (u : (orbifold (Subgroup.zpowers g)).carrier) (p : ℤ) :
    mode (restrictedY s u) p = Y u.val (p*n) := by
  change Y u.val ((-(-p-1)-1)*n) = _
  rw [show -(-p-1)-1 = p by omega]

def fixedRow (s : Sample (g^i) n) (pos : 0 < n) : OrdVModule U s.carrier where
  YM := restrictedY s
  vacuum_YM := by
    have nn : (n:ℤ) ≠ 0 := by omega
    have eq (p : ℤ) : mode (restrictedY s (U).vacuum) p =
        mode (1 : FormalDist (End ℂ s.carrier)) p := by
      rw [restricted_mode,mode_one]
      change s.twist.YM V.vacuum _ = _
      simp only [s.twist.vacuum_YM,show p*(n:ℤ) = -(n:ℤ) ↔ p = -1 by
        rw [show -(n:ℤ) = -1*n by ring,mul_left_inj' nn]]
    funext j
    simpa [mode] using eq (-j-1)
  truncation := by
    intro u x
    obtain ⟨K,hK⟩ := s.twist.truncation u.val x
    refine ⟨max 0 K,fun p hp => ?_⟩
    rw [restricted_mode]
    exact hK _ (le_trans (by omega : K ≤ p) (by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega) (show 0 ≤ p by omega)))
  jacobi := by
    intro u v x l p q
    simp only [restricted_mode]
    refine Eq.trans ?_ ((fixed_jacobi (s := s) pos u v.val x l p (q*n)).trans ?_)
    · apply finsum_congr
      intro j
      rw [show (q+j)*(n:ℤ) = q*n+j*n by ring,
        show (l+q-j)*(n:ℤ) = l*n+q*n-j*n by ring]
    · apply finsum_congr
      intro j
      rw [show (p+q-j)*(n:ℤ) = p*n+q*n-j*n by ring]
      rfl
  weight := s.twist.weight
  isInternal := s.twist.isInternal
  L0_weight := by
    intro h x hx
    rw [restricted_mode,one_mul]
    exact s.twist.L0_weight h x hx
  finrank := s.twist.finrank
  boundedBelow := s.twist.boundedBelow

def fixedSource (g : Aut V) : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) A where
  YM := V.Y.comp (orbifold (Subgroup.zpowers g)).carrier.subtype
  vacuum_YM := V.vacuum_Y
  truncation := fun _ _ => V.regularity _ _
  jacobi := fun u v x l m n => V.jacobi u.val v.val x l m n
  weight := adjWeight V
  isInternal := (adjointModule V).isInternal
  L0_weight := (adjointModule V).L0_weight
  finrank := (adjointModule V).finrank
  boundedBelow := (adjointModule V).boundedBelow

#print axioms fixed_jacobi
#print axioms fixedRow
#print axioms fixedSource
end MonsterRoute.PowerSectors.Desc
end
