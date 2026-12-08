import VacuumReturn

/-! With the fixed insertion first, ordinary intertwiner Jacobi gives
the triangular recursion for a product ending in the original row. -/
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


open VOA.TwistedReduction Fractional.Recovery
variable {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
local notation "X" => fixedRow s pos

theorem forward_step (u : (orbifold (Subgroup.zpowers g)).carrier) (v : B) (x : s.carrier)
    (l K : ℤ) (q : ℂ) (N : ℕ)
    (cu : ∀ i : ℕ, mode ((X).YM u) (K+i) x = 0)
    (cv : ∀ i : ℕ, N+1 ≤ i → Z.val (q+i) v x = 0)
    (cp : ∀ i : ℕ, N+1 ≤ i → W.smul (e.f u) (l+i) v = 0) :
    V.smul u.val (l+K) (Z.val q v x) =
      (∑ i ∈ range (N+1), cbinom (K:ℂ) i • Z.val (K+q-i) (W.smul (e.f u) (l+i) v) x) -
      ∑ i ∈ range N, Fractional.coeff l (i+1) •
        V.smul u.val (l+K-(i+1:ℕ)) (Z.val (q+(i+1:ℕ)) v x) := by
  have van (i : ℤ) (hi : 0 ≤ i) : mode ((X).YM u) (K+i) x = 0 := by
    simpa only [Int.toNat_of_nonneg hi] using cu i.toNat
  have t := Z.property.jacobi u v x l K q
  have right : (∑ᶠ i : ℤ, cbz K i • Z.val (K+q-i) (W.smul (e.f u) (l+i) v) x) =
      ∑ᶠ i : ℕ, cbinom (K:ℂ) i • Z.val (K+q-i) (W.smul (e.f u) (l+i) v) x := by
    symm
    apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro i hi
      rw [cbz_apply_neg _ hi,zero_smul]
    · intro i
      rw [cbz_natCast,Int.cast_natCast]
  change (∑ᶠ i : ℤ, (negOnePow i * cbz l i) •
    (V.smul u.val (l+K-i) (Z.val (q+i) v x) -
      negOnePow l • Z.val (l+q-i) v (mode ((X).YM u) (K+i) x))) =
    ∑ᶠ i : ℤ, cbz K i • Z.val (K+q-i) (W.smul (e.f u) (l+i) v) x at t
  rw [right,finsum_eq_sum_of_support_subset _ (s := (range (N+1)).image (fun i : ℕ => (i:ℤ))),
    finsum_nat_eq_sum_range (N+1) _ (fun i hi => by
      rw [cp i hi,map_zero,LinearMap.zero_apply,smul_zero])] at t
  · rw [sum_image (by exact Int.ofNat_injective.injOn)] at t
    simp only [Int.cast_natCast,cu,map_zero,smul_zero,sub_zero] at t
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
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)] at a
    apply hi
    dsimp only
    rw [a,van i (by omega),map_zero,PreVertexAlgebra.smul_zero_right,smul_zero,sub_zero,smul_zero]

theorem forward_expand (nb : b ≠ 0) (fx : ∀ v, z (e.f v) = e.f v)
    (u : (orbifold (Subgroup.zpowers g)).carrier) {v : B} (bv : v ∈ part z b⁻¹)
    (x : s.carrier) (a K B' : ℤ) (prod : ∀ t ≥ a, W.smul (e.f u) t v = 0)
    (cu : ∀ i : ℕ, mode ((X).YM u) (K+i) x = 0)
    (cv : ∀ t : ℤ, B' ≤ t → Z.val ((t:ℂ)/n) v x = 0)
    (d : ℕ) (l q : ℤ) (large : B' ≤ q+d) :
    expand W n (fun w k => singles Z z b k w x) (e.f u) v a (K*n) B' d l q =
      V.smul u.val (l+K) (Z.val ((q:ℂ)/n) v x) := by
  have ge (i : ℕ) : (i:ℤ) ≤ i*n := le_mul_of_one_le_right (by omega) (by omega)
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  induction d generalizing l q with
  | zero => rw [expand,cv _ (by omega),PreVertexAlgebra.smul_zero_right]
  | succ d ih =>
    rw [expand]
    split
    · rename_i high
      rw [cv _ high,PreVertexAlgebra.smul_zero_right]
    rw [forward_step Z u v x l K _ (width a B' l q) cu
      (fun i hi => by
        rw [← Int.cast_natCast i,← grid_shift pos]
        apply cv
        have := ge i
        unfold width at hi
        omega)
      (fun i hi => prod _ (by unfold width at hi; omega))]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have h : W.smul (e.f u) (l+i) v ∈ part z b⁻¹ := by
        simpa only [one_mul] using multiply (fixed.mpr (fx u)) bv (l+i)
      change _ • Z.val (((K*n+q-i*n:ℤ):ℂ)/n)
        (avg z n b⁻¹ (W.smul (e.f u) (l+i) v)) x = _
      rw [avg_self pos (inv_ne_zero nb) h,
        show ((K*n:ℤ):ℂ)/n = K by push_cast; field_simp,
        show K*(n:ℤ)+q-i*n = q+(K-i)*n by ring,grid_shift pos,Int.cast_sub,Int.cast_natCast,
        ← add_sub_assoc,add_comm ((q:ℂ)/n)]
    · refine sum_congr rfl fun i _ => ?_
      rw [ih _ _ (by have := ge (i+1); omega),grid_shift pos,Int.cast_natCast]
      congr 2
      ring

#print axioms forward_expand
end MonsterRoute.PowerSectors.Desc
end
