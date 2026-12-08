import ColumnHom
import VOA.Modules.SelfDualContragredient

/-! A full conformal inclusion restricts the invariant form to a
module form on the entire larger algebra. This identifies its
restricted dual over the smaller algebra without any fusion rule. -/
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


theorem powers_along (e : Inclusion V W) (u : A) (j : ℕ) :
    e.f ((V.L 1 ^ j) u) = (W.L 1 ^ j) (e.f u) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',pow_succ' (W.L 1),End.mul_apply,End.mul_apply,
      e.hom.map_L e.conformal,ih]

def alongForm (e : Inclusion V W) (iv : Q.IsFullyInvariant) (rd : Q.leftRadical = ⊥) :
    ModuleForm (along e) where
  β := Q.form
  ortho := by
    intro h k x y hx hy ne
    have a : W.L 0 x = h • x := (adjointModule W).L0_weight h x hx
    have b : W.L 0 y = k • y := (adjointModule W).L0_weight k y hy
    have eq := Q.L0_adj x y
    rw [a,b,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp (show (h-k)*Q.form x y = 0 by rw [sub_mul,eq,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
  full := by
    intro d u du p x y
    change Q.form (W.smul (e.f u) p x) y = _
    rw [iv d _ (e.grade d du) p]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    rw [← powers_along]
    rfl
  nondeg := by
    intro x h
    have t : x ∈ Q.leftRadical := by
      rw [InvariantForm.mem_leftRadical]
      exact LinearMap.ext h
    rwa [rd,Submodule.mem_bot] at t

def sourceInclusion (g : Aut V) : ExtendsFixed g V where
  f := (orbifold (Subgroup.zpowers g)).carrier.subtype
  inj := Submodule.subtype_injective _
  hom := {
    map_vacuum := rfl
    map_smul := by intros; rfl
  }
  conformal := rfl

def sourceForm (g : Aut V) (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥) :
    ModuleForm (fixedSource g) := alongForm (sourceInclusion g) iv rd

#print axioms alongForm
#print axioms sourceForm
end MonsterRoute.PowerSectors.Desc
end
