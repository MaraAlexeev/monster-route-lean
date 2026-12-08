import ExactReturns
import ColumnFixedJacobi

/-! The two ways of composing with a fixed insertion agree on the
ordinary output. These identities allow a moving state in any phase. -/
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

theorem terminal_fixed (u : (orbifold (Subgroup.zpowers g)).carrier)
    (m : ℤ) (x : T.space j) :
    T.terminal j (C.field (e.f u) (m*n) x) = V.smul u.val m (T.terminal j x) := by
  have h := vacuum_commute (T.rows T.baseIndex).Z u m (x T.baseIndex).val
  change V.smul _ _ _ = vacuumMap _ (mode (restrictedY (T.rows T.baseIndex).X u) m _) at h
  rw [restricted_mode] at h
  change vacuumMap _ (C.field (e.f u) (m*n) x T.baseIndex).val = _
  rw [C.fixed_field]
  exact h.symm

theorem fixed_put (k : Fin n) (u : (orbifold (Subgroup.zpowers g)).carrier)
    (m : ℤ) (x : T.cell j k) :
    ∃ y : T.cell j k, C.field (e.f u) (m*n) (T.put j k x) = T.put j k y ∧
      y.val = mode ((fixedRow (T.rows k).X T.pos).YM u) m x.val := by
  let y : T.cell j k := ⟨_,fixed_piece (pos := T.pos) (T.rows k).law.row u m x.property⟩
  refine ⟨y,?_,rfl⟩
  funext i
  apply Subtype.ext
  rw [C.fixed_field,put,LinearMap.single_apply,LinearMap.single_apply]
  by_cases eq : i = k
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
    exact (LinearMap.congr_fun (restricted_mode (s := (T.rows k).X) u m) x.val).symm
  · rw [Pi.single_eq_of_ne eq,Pi.single_eq_of_ne eq,Submodule.coe_zero,map_zero]

theorem terminal_moving (sv : V.IsSimple) (k : Fin n) (v : B) (q : ℤ) (x : T.cell j k) :
    T.terminal j (C.field v q (T.put j k x)) =
      (T.rows k).Z.val ((q:ℂ)/n) (avg T.z n (T.a^k.val)⁻¹ v) x.val :=
  C.exact_returns sv k x v q

theorem terminal_after_fixed (sv : V.IsSimple) (k : Fin n)
    (v : B) (q : ℤ) (u : (orbifold (Subgroup.zpowers g)).carrier)
    (m : ℤ) (x : T.cell j k) :
    T.terminal j (C.field v q (C.field (e.f u) (m*n) (T.put j k x))) =
      (T.rows k).Z.val ((q:ℂ)/n) (avg T.z n (T.a^k.val)⁻¹ v)
        (mode ((fixedRow (T.rows k).X T.pos).YM u) m x.val) := by
  obtain ⟨y,eq,h⟩ := C.fixed_put k u m x
  rw [eq,C.terminal_moving sv,h]

theorem avg_second (u : (orbifold (Subgroup.zpowers g)).carrier) (v : B) (m : ℤ) (b : ℂ) :
    avg T.z n b (W.smul (e.f u) m v) = W.smul (e.f u) m (avg T.z n b v) := by
  change _ = mode (W.Y (e.f u)) m (avg T.z n b v)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul,(T.z^l).map_smul',power (fixed.mpr (T.fixed_image u)),one_pow,one_smul]
  rfl

theorem avg_first (u : (orbifold (Subgroup.zpowers g)).carrier) (v : B) (m : ℤ) (b : ℂ) :
    avg T.z n b (W.smul v m (e.f u)) = W.smul (avg T.z n b v) m (e.f u) := by
  let L : B →ₗ[ℂ] B :=
    { toFun := fun w => W.smul w m (e.f u)
      map_add' := fun x y => W.smul_add_left x y m _
      map_smul' := fun c x => W.smul_smul_left c x m _ }
  change _ = L (avg T.z n b v)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul,(T.z^l).map_smul',power (fixed.mpr (T.fixed_image u)),one_pow,one_smul]
  rfl

#print axioms terminal_after_fixed
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
