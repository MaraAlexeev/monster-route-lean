import SimpleColumn
import SelectColumn

/-! Reverse the common inclusion. The vacuum coefficient gives an
explicit projection from the old theory onto the original cell. -/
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

theorem inside (u) : (forgetFixed T.z).f u ∈ LinearMap.range e.f :=
  (T.fx _).mp (u.property T.z (Subgroup.mem_zpowers T.z))

def inverseCopy := e.factor (forgetFixed T.z) T.inside

def back : ExtendsFixed T.z V := (forgetFixed g).comp T.inverseCopy

theorem back_apply (u) : e.f (T.inverseCopy.f u) = u.val :=
  e.factor_apply _ T.inside u

theorem back_image (x) : g x = x ↔ x ∈ LinearMap.range T.back.f := by
  constructor
  · intro hx
    let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨x,fixed_mem g hx⟩
    let u : (orbifold (Subgroup.zpowers T.z)).carrier :=
      ⟨e.f v,fixed_mem T.z (T.fixed_image v)⟩
    have eq : T.inverseCopy.f u = v := e.inj (T.back_apply u)
    exact ⟨u,congrArg Subtype.val eq⟩
  · rintro ⟨u,rfl⟩
    exact (T.inverseCopy.f u).property g (Subgroup.mem_zpowers g)

theorem lift_projection (sv : V.IsSimple) (j : Fin n) :
    ∃ L : A →ₗ[ℂ] T.cell j T.baseIndex,
      ∀ x, T.output j (L x) = avg g n (Fractional.root n ^ j.val) x := by
  obtain ⟨J,left⟩ := (T.output j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (T.output_injective j))
  refine ⟨J.comp (avg g n (Fractional.root n ^ j.val)),fun x => ?_⟩
  have pr := Fractional.primitive T.pos
  have h : avg g n (Fractional.root n ^ j.val) x ∈ LinearMap.range (T.output j) := by
    rw [T.output_range sv]
    exact avg_mem T.per (pow_ne_zero _ (pr.ne_zero T.pos.ne'))
      (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) x
  obtain ⟨y,hy⟩ := h
  rw [LinearMap.comp_apply,← hy]
  exact congrArg (T.output j) (LinearMap.congr_fun left y)

theorem avg_action (v : (orbifold (Subgroup.zpowers g)).carrier) (m : ℤ) (x : A) (b : ℂ) :
    avg g n b (V.smul v.val m x) = V.smul v.val m (avg g n b x) := by
  change _ = mode (V.Y v.val) m (avg g n b x)
  rw [avg_val,avg_val,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have ph : v.val ∈ part g 1 := fixed.mpr (v.property g (Subgroup.mem_zpowers g))
  rw [map_smul,(g^l).map_smul',power ph,one_pow,one_smul]
  rfl

namespace Column
variable {T} (C : T.Column j)

theorem projection_action (L : A →ₗ[ℂ] T.cell j T.baseIndex)
    (eq : ∀ x, T.output j (L x) = avg g n (Fractional.root n ^ j.val) x)
    (u : (orbifold (Subgroup.zpowers T.z)).carrier) (m : ℤ) (x : A) :
    T.put j T.baseIndex (L (V.smul (T.back.f u) m x)) =
      C.field u.val ((n:ℤ)*m) (T.put j T.baseIndex (L x)) := by
  let v := T.inverseCopy.f u
  have ph : e.f v ∈ part T.z (T.a^T.baseIndex.val/T.a^T.baseIndex.val) := by
    rw [div_self (T.nz _)]
    exact fixed.mpr (T.fixed_image v)
  rw [← T.back_apply u,mul_comm (n:ℤ),C.pure _ _ ph]
  apply congrArg (T.put j T.baseIndex)
  apply T.output_injective j
  rw [eq]
  change avg g n _ (V.smul v.val m x) =
    vacuumMap (T.rows T.baseIndex).Z (C.arrow T.baseIndex T.baseIndex (m*n) (e.f v) (L x)).val
  rw [avg_action,← eq,C.fixed_diag]
  have h := vacuum_commute (T.rows T.baseIndex).Z v m (L x).val
  change V.smul _ _ _ = vacuumMap _ (mode (restrictedY (T.rows T.baseIndex).X v) m (L x).val) at h
  rw [restricted_mode] at h
  exact h

#print axioms projection_action
end Column
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
