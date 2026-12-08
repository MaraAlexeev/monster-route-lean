import IdentifyReturns
import ByColumn

/-! Equality on arbitrary sums of weights. Every nonzero complex
coefficient occurs on the native grid, in the prescribed phase. -/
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


open VOA.LogTensor VOA.Huang.LiRegular
variable {e : ExtendsFixed g W}
variable (pos : 0 < n) (per : g^n = 1)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule)
    (p : ℤ)
local notation "Z" => genuine pos per iv rd iq rq H p (-p-1)
local notation "Y" => firstSwap pos per H p

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (pass : Passage s r P z b)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    {y : B} {x : s.carrier}
    (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
local notation "C" => tensorAt data na ra
include data na ra pass eq hy hx

variable (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
include pz nb rb

theorem all_modes {D : ℕ} (pd : 0 < D) (u : ℤ) :
    (Z).val ((u:ℂ)/D) y x = modes W s D (vertical W s pos per C) u y x := by
  exact on_rectangle pos pass.row na ra pz nb rb
    (fun v w => (Z).val ((u:ℂ)/D) v w = modes W s D (vertical W s pos per C) u v w)
    (fun _ _ _ _ mv hw bv aw => return_equals_modes pos per iv rd iq rq H p data na ra
      pass eq bv aw mv hw pd u)
    (fun _ _ _ a c => by rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,a,c])
    (fun _ _ _ a c => by rw [map_add,map_add,a,c]) hy hx

theorem all_support {q : ℂ} (live : (Z).val q y x ≠ 0) :
    (Z).val q y x ∈ part g a ∧ ∃ u : ℤ, q = (u:ℂ)/n := by
  classical
  let S : Submodule ℂ A := if ∃ u : ℤ, q = (u:ℂ)/n then part g a else ⊥
  have h : (Z).val q y x ∈ S := by
    refine on_rectangle pos pass.row na ra pz nb rb (fun v w => (Z).val q v w ∈ S) ?_
      (fun _ _ _ u v => by rw [map_add,LinearMap.add_apply]; exact S.add_mem u v)
      (fun _ _ _ u v => by rw [map_add]; exact S.add_mem u v) hy hx
    intro m h v w mv hw bv aw
    by_cases nv : v = 0
    · rw [nv,map_zero,LinearMap.zero_apply]
      exact S.zero_mem
    by_cases nw : w = 0
    · rw [nw,map_zero]
      exact S.zero_mem
    obtain ⟨j,hj⟩ := offset pos data na ra bv mv aw hw nv nw
    rw [return_read _ mv hw _ (return_equals_vertical pos per iv rd iq rq H p data na ra
      pass eq bv aw mv hw hj),readAt]
    split
    next hd =>
      have grid : ∃ u : ℤ, q = (u:ℂ)/n := by
        refine ⟨j+n*(2*m-hd.choose),?_⟩
        have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
        push_cast
        rw [add_div,hj,mul_div_cancel_left₀ _ nn,← hd.choose_spec]
        ring
      rw [show S = part g a from ite_eq_left grid]
      exact (vertical_grade pos per data na ra pass bv aw mv hw hj _).2
    · exact S.zero_mem
  unfold S at h
  split at h
  · exact ⟨h,by assumption⟩
  · exact False.elim (live ((Submodule.mem_bot ℂ).mp h))

#print axioms all_modes
#print axioms all_support
end MonsterRoute.PowerSectors.Desc
end
