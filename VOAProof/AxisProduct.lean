import AxisPair
import CommonForm
import AllReturns

/-! The first column fixes the absolute scale. After identifying
the two copies of the fixed algebra, the return of any opposite
pair is exactly its original product in the destination. -/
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

theorem axis_product (data : ThreePoints F Q s r P z b)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    (norm : F.form V.vacuum V.vacuum = Q.form W.vacuum W.vacuum)
    (pz : z^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (fixedRange : ∀ u, z u = u ↔ u ∈ LinearMap.range e.f)
    {y w} (hy : y ∈ part z b⁻¹) (bw : w ∈ part z b) (q : ℤ) :
    ∃ v : (orbifold (Subgroup.zpowers g)).carrier, (Z).val (q:ℂ) y (P w) = v.val ∧ W.smul y q w = e.f v := by
  have fix : W.smul y q w ∈ part z 1 := by
    simpa only [inv_mul_cancel₀ nb] using multiply hy bw q
  obtain ⟨v,hv⟩ := (fixedRange _).mp (fixed.mp fix)
  refine ⟨v,sub_eq_zero.mp ?_,hv.symm⟩
  have out : (Z).val (q:ℂ) y (P w) ∈ part g 1 := by
    by_cases nz : (Z).val (q:ℂ) y (P w) = 0
    · rw [nz]
      exact Submodule.zero_mem _
    exact (all_support pos per iv rd iq rq H p data one_ne_zero (one_pow n) axis.pass eq hy
      (by rw [axis.neutral,one_smul]) pz nb rb nz).1
  apply fixed_tests pos per iv rd
  · rw [map_sub,fixed.mp out,v.property g (Subgroup.mem_zpowers g)]
  intro u
  have a : F.form v.val u.val = Q.form (e.f v) (e.f u) :=
    common_form (sourceInclusion g) e iv iq norm v u
  rw [map_sub,LinearMap.sub_apply,axis_pair per iv rd iq rq axis p q bw pz nb rb,a,hv,sub_self]

#print axioms axis_product
end MonsterRoute.PowerSectors.Desc
end
