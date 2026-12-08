import FixedTest
import InteriorResidue

/-! The calculated interior action agrees with the actual fixed
action on every row and column. This includes the vacuum and all
conformal modes. -/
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
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

variable (row : Row s r) (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fx : ∀ v, z (e.f v) = e.f v)
    (c : ℕ) (align : b^c = (Fractional.root n ^ j.val)^i)
    (low : ℝ) (nonpos : low ≤ 0) (below : low ≤ s.w.re)
local notation "X" => fixedRow s pos

variable (per : g^n = 1)
include per row pz nb rb fx align nonpos below

theorem Reader.fixed_on_weight {m : ℤ} {v : (orbifold (Subgroup.zpowers g)).carrier}
    (mv : v ∈ (orbifoldVOA (Subgroup.zpowers g)).grading m)
    {h x} (wx : x ∈ s.twist.weight h) (jx : x ∈ piece s r j) (q : ℤ) :
    (D.interior s c low (singles Z z b) (q*n) (e.f v) x).val = mode ((X).YM v) q x := by
  rw [D.on_weight s c low _ (e.grade _ mv) wx]
  let t := h+m-((q*(n:ℤ):ℤ):ℂ)/n-1
  let E := D.window t
  have wt : mode ((X).YM v) q x ∈ s.twist.weight t := by
    change mode (restrictedY s v) q x ∈ _
    rw [restricted_mode]
    exact shifts s.twist pos (by rw [pow_right_comm,per,one_pow])
      ((sourceInclusion g).grade _ mv) wx _
  let w : sliceAt s r j t := ⟨⟨_,fixed_piece row v q jx⟩,wt⟩
  have val : E.decode (fun k => bounded W n (D.index*c) (singles Z z b) D.u (D.degree+m)
      (bound n low h D.degree) (bound n low h m) k.val (q*n) (e.f v) x) = w := by
    refine Eq.trans ?_ (E.left w)
    apply congrArg E.decode
    funext l
    exact D.fixed_test (per := per) row pz nb rb fx c align low nonpos below mv wx jx q l.val
  exact congrArg (fun a : sliceAt s r j t => a.val.val) val

theorem Reader.fixed_action (v : (orbifold (Subgroup.zpowers g)).carrier)
    {x} (jx : x ∈ piece s r j) (q : ℤ) :
    (D.interior s c low (singles Z z b) (q*n) (e.f v) x).val = mode ((X).YM v) q x := by
  have pr := Fractional.primitive pos
  have na := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have ra : (Fractional.root n ^ j.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  refine by_column pos row na ra (fun y =>
    (D.interior s c low (singles Z z b) (q*n) (e.f v) y).val = mode ((X).YM v) q y) ?_
    (fun _ _ a b => by rw [map_add,Submodule.coe_add,map_add,a,b]) (End.mem_eigenspace_iff.mp jx)
  intro h y hy ay
  refine DoubleCover.by_grade (orbifoldVOA (Subgroup.zpowers g)) (fun u =>
    (D.interior s c low (singles Z z b) (q*n) (e.f u) y).val = mode ((X).YM u) q y) ?_ ?_ v
  · intro m u mu
    exact D.fixed_on_weight row pz nb rb fx c align low nonpos below per mu hy
      (End.mem_eigenspace_iff.mpr ay) q
  · intro u w a b
    rw [map_add,map_add,LinearMap.add_apply,Submodule.coe_add,a,b,map_add]
    rfl

#print axioms Reader.fixed_action
end MonsterRoute.PowerSectors.Desc
end
