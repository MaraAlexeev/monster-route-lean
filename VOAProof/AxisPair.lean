import LastExpansion
import FirstAxis

/-! At the common column the three rotations reproduce the original
product, including its scalar. First compare against homogeneous
vectors of the fixed algebra. -/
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


open VOA.LogTensor
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
local notation "U" => orbifoldVOA (Subgroup.zpowers g)

variable (per : g^n = 1)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (axis : AxisData e z b s r P pos H) (p : ℤ)
local notation "Z" => genuine pos per iv rd iq rq H p (-p-1)
include axis

theorem axis_test {m h : ℤ} {y w} (my : y ∈ W.grading m) (hw : w ∈ W.grading h)
    (bw : w ∈ part z b) (q : ℤ) {d : ℕ} {v : (orbifold (Subgroup.zpowers g)).carrier} (dv : v ∈ (U).grading d) :
    F.form ((Z).val (q:ℂ) y (P w)) v.val = Q.form (W.smul y q w) (e.f v) := by
  have flip (u : B) : Q.form.flip (e.f v) u = Q.form u (e.f v) := rfl
  have kill (l : ℕ) (hl : l ≥ d+1) (u : B) :
      Q.form.flip (e.f v) ((W.L (-1)^l) u) = 0 := by
    rw [flip,move_right,W.L_one_pow_eq_zero (e.grade _ dv) (by omega),map_zero]
  have stop (t : ℕ) (ht : t ≥ h.toNat+1) : (lower s^t) (P w) = 0 := by
    rw [axis_lower axis,W.L_one_pow_eq_zero hw (by omega),map_zero]
  rw [last_sum pos per iv rd iq rq H p (axis_weight axis hw) y (v := v.val) (d := d) ((sourceInclusion g).grade _ dv)
    (q:ℂ) stop,turn_int]
  have t := ordinary_skew W (-p-1) q y w _ _ kill
  refine Eq.trans ?_ t.symm
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [flip,move_right,iq h w hw,← powers_along e]
  apply congrArg (fun a : ℂ => coeff l • ((-1:ℂ)^h • a))
  refine sum_congr rfl fun j _ => ?_
  rw [axis_lower axis]
  have a' := first_axis axis per p Q my (L_phase 1 bw j) (((U).L 1^l) v)
    (2*h-(q+l)-2-j)
  push_cast at a'
  have u := powers_along (sourceInclusion g) v l
  change (((U).L 1^l) v).val = (V.L 1^l) v.val at u
  rw [u] at a'
  exact congrArg (fun a : ℂ => ((j.factorial:ℂ)⁻¹) • a) a'

theorem axis_pair (q : ℤ) {y w} (bw : w ∈ part z b) (pz : z^n = 1)
    (nb : b ≠ 0) (rb : b^n = 1) (v : (orbifold (Subgroup.zpowers g)).carrier) :
    F.form ((Z).val (q:ℂ) y (P w)) v.val = Q.form (W.smul y q w) (e.f v) := by
  refine by_part pos pz nb rb (fun u =>
    F.form ((Z).val (q:ℂ) y (P u)) v.val = Q.form (W.smul y q u) (e.f v)) ?_
    (fun _ _ a c => by simp only [map_add,W.smul_add_right,LinearMap.add_apply,a,c]) bw
  intro h u hu bu
  refine DoubleCover.by_grade W (fun a =>
    F.form ((Z).val (q:ℂ) a (P u)) v.val = Q.form (W.smul a q u) (e.f v)) ?_
    (fun _ _ a c => by simp only [map_add,W.smul_add_left,LinearMap.add_apply,a,c]) y
  intro m t mt
  refine DoubleCover.by_grade U (fun a =>
    F.form ((Z).val (q:ℂ) t (P u)) a.val = Q.form (W.smul t q u) (e.f a)) ?_
    (fun _ _ a c => by simp only [Submodule.coe_add,map_add,a,c]) v
  intro d a da
  by_cases neg : d < 0
  · rw [(U).positivity d neg,Submodule.mem_bot] at da
    subst a
    simp
  exact axis_test per iv rd iq rq axis p mt hu bu q (d := d.toNat) (v := a)
    (by rwa [Int.toNat_of_nonneg (le_of_not_gt neg)])

#print axioms axis_pair
end MonsterRoute.PowerSectors.Desc
end
