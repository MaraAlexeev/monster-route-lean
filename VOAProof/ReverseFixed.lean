import CrossIterate
import BoundedPair

/-! Jacobi with a moving insertion first and a fixed insertion
second. The numerator of the moving mode can be fractional. -/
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


open VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))

local notation "X" => fixedRow s pos

theorem reverse_fixed (u : B) (v : (orbifold (Subgroup.zpowers g)).carrier) (x : s.carrier) (l q : ℤ) (K : ℂ) :
    (∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
      (Z.val (l+K-i) u (mode ((X).YM v) (q+i) x) -
        negOnePow l • V.smul v.val (l+q-i) (Z.val (K+i) u x))) =
      ∑ᶠ i : ℕ, cbinom K i • Z.val (K+q-i) (W.smul u (l+i) (e.f v)) x := by
  rw [flipped_iterate]
  have t := Z.property.jacobi v u x l q K
  have right : (∑ᶠ i : ℕ, cbinom (q:ℂ) i •
        Z.val (K+q-i) (W.smul (e.f v) (l+i) u) x) =
      ∑ᶠ i : ℤ, cbz q i • Z.val (q+K-i) (mode ((along e).YM v) (l+i) u) x := by
    apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro i hi
      rw [cbz_apply_neg _ hi,zero_smul]
    · intro i
      rw [cbz_natCast,Int.cast_natCast,add_comm K]
      rfl
  rw [right,← t,smul_finsum]
  apply finsum_congr
  intro i
  change _ = -negOnePow l • (negOnePow i * cbz l i) •
    (V.smul v.val (l+q-i) (Z.val (K+i) u x) -
      negOnePow l • Z.val (l+K-i) u (mode ((X).YM v) (q+i) x))
  rw [smul_comm (-negOnePow l)]
  congr 1
  rw [neg_smul,smul_sub,smul_smul,show negOnePow l * negOnePow l = 1 from sgn_mul_self l,one_smul]
  abel

theorem neutral_step (u : B) (v : (orbifold (Subgroup.zpowers g)).carrier) (x : s.carrier) (l q : ℤ) (K : ℂ) (N : ℕ)
    (cu : ∀ i : ℕ, Z.val (K+i) u x = 0)
    (cv : ∀ i : ℕ, N+1 ≤ i → mode ((X).YM v) (q+i) x = 0)
    (cp : ∀ i : ℕ, N+1 ≤ i → W.smul u (l+i) (e.f v) = 0) :
    Z.val (l+K) u (mode ((X).YM v) q x) =
      (∑ i ∈ range (N+1), cbinom K i • Z.val (K+q-i) (W.smul u (l+i) (e.f v)) x) -
      ∑ i ∈ range N, Fractional.coeff l (i+1) •
        Z.val (l+K-((i+1:ℕ):ℂ)) u (mode ((X).YM v) (q+(i+1:ℕ)) x) := by
  have van (i : ℤ) (hi : 0 ≤ i) : Z.val (K+i) u x = 0 := by
    have a := cu i.toNat
    rwa [← Int.cast_natCast,Int.toNat_of_nonneg hi] at a
  have t := reverse_fixed Z u v x l q K
  rw [finsum_eq_sum_of_support_subset _ (s := (range (N+1)).image (fun i : ℕ => (i:ℤ))),
    finsum_nat_eq_sum_range (N+1) _ (fun i hi => by
      rw [cp i hi,map_zero,LinearMap.zero_apply,smul_zero])] at t
  · rw [sum_image (by exact Int.ofNat_injective.injOn)] at t
    simp only [Int.cast_natCast,cu,PreVertexAlgebra.smul_zero_right,smul_zero,sub_zero] at t
    rw [sum_range_succ'] at t
    simp only [Nat.cast_zero,sub_zero,add_zero,cbz_zero,
      show negOnePow 0 = 1 by simp [negOnePow],one_mul,one_smul] at t
    exact eq_sub_of_add_eq ((add_comm _ _).trans t)
  · intro i hi
    by_cases h : i < 0
    · exact False.elim (hi (by dsimp only; rw [cbz_apply_neg _ h,mul_zero,zero_smul]))
    refine mem_image.mpr ⟨i.toNat,?_,by omega⟩
    by_contra no
    have a := cv i.toNat (by simpa using no)
    rw [Int.toNat_of_nonneg (by omega)] at a
    apply hi
    dsimp only
    rw [a,map_zero,van i (by omega)]
    simp

#print axioms reverse_fixed
#print axioms neutral_step
end MonsterRoute.PowerSectors.Desc
end
