import InteriorFixed

/-! Inserting the vacuum in a return operator gives a constant map.
On the original row it identifies the ordinary output coordinates
in which every other return can be read. -/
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

def vacuumMap := Z.val (-1) W.vacuum

theorem vacuum_vanish (t : ℂ) (ne : t ≠ -1) (x : s.carrier) :
    Z.val t W.vacuum x = 0 := by
  have h := io_derivatives Z (t+1) W.vacuum x 1
  have zero : W.L (-1) W.vacuum = 0 := W.smul_vacuum_nonneg _ le_rfl
  have a : -1 + -t ≠ 0 := by intro eq; apply ne; linear_combination -eq
  simpa [zero,smul_eq_zero,a] using h.symm

theorem vacuum_commute (v : (orbifold (Subgroup.zpowers g)).carrier) (p : ℤ) (x : s.carrier) :
    V.smul v.val p (vacuumMap Z x) =
      vacuumMap Z (mode ((fixedRow s pos).YM v) p x) := by
  apply sub_eq_zero.mp
  refine (Z.property.commutator v W.vacuum x p (-1)).trans
    (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
  rcases lt_or_ge i 0 with neg|nonneg
  · rw [cbz_apply_neg _ neg,zero_smul]
  · have h : mode ((along e).YM v) i W.vacuum = 0 :=
      W.smul_vacuum_nonneg (e.f v) nonneg
    rw [h,map_zero,LinearMap.zero_apply,smul_zero]

theorem vacuum_fixed (v : (orbifold (Subgroup.zpowers g)).carrier) (p : ℤ) (x : s.carrier) :
    Z.val (p:ℂ) (e.f v) x = V.smul v.val p (vacuumMap Z x) := by
  rw [vacuum_commute]
  have h := reverse_fixed Z W.vacuum v x (-1) p 0
  rw [finsum_eq_single _ (0:ℤ),finsum_eq_single _ (0:ℕ)] at h
  · have hz := vacuum_vanish Z 0 (by norm_num) x
    simpa [vacuumMap,cbz_zero,cbinom_zero,negOnePow,hz,PreVertexAlgebra.smul_vacuum_left,
      PreVertexAlgebra.smul_zero_right] using h.symm
  · intro i ne
    have cz : cbinom 0 i = 0 := by
      rw [cbinom,prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero ne)) (by simp),zero_div]
    rw [cz,zero_smul]
  · intro i ne
    rcases lt_or_ge i 0 with neg|nonneg
    · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
    · have a : ((-1:ℤ):ℂ)+0-i ≠ -1 := by
        push_cast
        intro eq
        exact ne (by exact_mod_cast (show (i:ℂ) = 0 by linear_combination -eq))
      have b : 0+(i:ℂ) ≠ -1 := by
        intro eq
        have t : i = -1 := by exact_mod_cast (show (i:ℂ) = -1 by linear_combination eq)
        omega
      rw [vacuum_vanish Z _ a,vacuum_vanish Z _ b,PreVertexAlgebra.smul_zero_right,
        smul_zero,sub_zero,smul_zero]

#print axioms vacuum_fixed
end MonsterRoute.PowerSectors.Desc
end
