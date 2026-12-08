import TerminalModes

/-! Projected mixed Jacobi in both orders. The moving numerator can
be fractional. No joint Jacobi assumption is used. -/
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


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

namespace Column
variable {T} (C : T.Column j)

def AtTerminal (u v : B) (x : T.space j) (p k m : ℤ) : Prop :=
  T.terminal j (∑ᶠ i, C.lhs u v x p k m i) =
    T.terminal j (∑ᶠ i, C.rhs u v x p k m i)

theorem fixed_first (sv : V.IsSimple) (r : Fin n) (x : T.cell j r)
    (u : (orbifold (Subgroup.zpowers g)).carrier) (v : B) (p k m : ℤ) :
    C.AtTerminal (e.f u) v (T.put j r x) p (k*n) m := by
  let w := avg T.z n (T.a^r.val)⁻¹ v
  have h := (T.rows r).Z.property.jacobi u w x.val p k ((m:ℂ)/n)
  unfold AtTerminal
  rw [map_finsum _ (C.lhs_finite _ _ _ _ _ _),map_finsum _ (C.rhs_finite _ _ _ _ _ _)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply finsum_congr
    intro i
    rw [lhs,map_smul,map_sub,map_smul,← add_mul,← sub_mul,C.terminal_fixed,
      C.terminal_moving sv,← add_mul,C.terminal_after_fixed sv,grid_shift T.pos,
      show p*(n:ℤ)+m-i*n = m+(p-i)*n by ring,grid_shift T.pos,Int.cast_sub,
      ← add_sub_assoc,add_comm ((m:ℂ)/n) (p:ℂ),add_comm ((m:ℂ)/n) (i:ℂ)]
    rfl
  · have nn : (n:ℂ) ≠ 0 := by exact_mod_cast T.pos.ne'
    symm
    apply VOA.FieldCombinatorics.finsum_nat_to_int
    · intro i hi
      rw [cbz_apply_neg _ hi,zero_smul]
    · intro i
      rw [rhs,show ((k*n:ℤ):ℂ)/n = k by push_cast; field_simp,map_smul,C.terminal_moving sv,avg_second,VOA.TwistedReduction.cbz_natCast,Int.cast_natCast,
        show k*(n:ℤ)+m-i*n = m+(k-i)*n by ring,grid_shift T.pos,Int.cast_sub,Int.cast_natCast,
        ← add_sub_assoc,add_comm ((m:ℂ)/n)]
      rfl

theorem fixed_second (sv : V.IsSimple) (r : Fin n) (x : T.cell j r)
    (v : B) (u : (orbifold (Subgroup.zpowers g)).carrier) (p k m : ℤ) :
    C.AtTerminal v (e.f u) (T.put j r x) p k (m*n) := by
  let w := avg T.z n (T.a^r.val)⁻¹ v
  have h := reverse_fixed (T.rows r).Z w u x.val p m ((k:ℂ)/n)
  unfold AtTerminal
  rw [map_finsum _ (C.lhs_finite _ _ _ _ _ _),map_finsum _ (C.rhs_finite _ _ _ _ _ _)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply finsum_congr
    intro i
    rw [lhs,map_smul,map_sub,map_smul,← add_mul,← add_mul,← sub_mul,
      C.terminal_after_fixed sv,C.terminal_fixed,C.terminal_moving sv,grid_shift T.pos,
      show p*(n:ℤ)+k-i*n = k+(p-i)*n by ring,grid_shift T.pos,Int.cast_sub,
      ← add_sub_assoc,add_comm ((k:ℂ)/n)]
  · apply finsum_congr
    intro i
    rw [rhs,map_smul,C.terminal_moving sv,avg_first,
      show k+m*(n:ℤ)-i*n = k+(m-i)*n by ring,grid_shift T.pos,Int.cast_sub,Int.cast_natCast,
      ← add_sub_assoc]

#print axioms fixed_first
#print axioms fixed_second
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
