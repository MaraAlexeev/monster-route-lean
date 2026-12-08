import VOA.Core.SimpleImage
import VOA.Core.DeformationLiftedModes
import VOA.Modularity.Twisted

/-!
Necessary consequences of a cyclic orbifold extension, over LeanVOA v1.1.
The fixed-point algebra alone is not the orbifold extension. Everything here
applies to ANY conformal extension of the fixed points; this weaker condition
is used only for necessary properties, never to manufacture an orbifold step.
-/
namespace MonsterRoute
open VOA
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

/-- An embedding that preserves the conformal vector as well as the VOA products. -/
structure Inclusion (V : VertexOperatorAlgebra A) (W : VertexOperatorAlgebra B) where
  f : A →ₗ[ℂ] B
  inj : Function.Injective f
  hom : IsVOAHom V W f
  conformal : f V.conformalVector = W.conformalVector

-- Extract the central coefficient in the [L₂,L₋₂] relation on an arbitrary vector.
theorem central_term (V : VertexOperatorAlgebra A) (a : A) :
    V.L 2 (V.L (-2) a) - V.L (-2) (V.L 2 a) =
    (4:ℂ) • V.L 0 a + (V.centralCharge / 2) • a := by
  have h := LinearMap.congr_fun (V.L_virasoro 2 (-2)) a
  rw [LieRing.of_associative_ring_bracket, ite_eq_left (by norm_num),
    show (2:ℤ) + -2 = 0 by norm_num] at h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply] at h
  rw [h]
  congr 2 <;> push_cast <;> ring

theorem Inclusion.charge (e : Inclusion V W) (nz : W.vacuum ≠ 0) :
    W.centralCharge = V.centralCharge := by
  have h := congrArg e.f (central_term V V.vacuum)
  rw [map_sub, e.hom.map_L e.conformal, e.hom.map_L e.conformal,
      e.hom.map_L e.conformal, e.hom.map_L e.conformal, map_add, map_smul, map_smul,
      e.hom.map_L e.conformal, e.hom.map_vacuum, central_term] at h
  have k := add_left_cancel h
  have t := sub_eq_zero.mpr k
  rw [← sub_smul, smul_eq_zero] at t
  have hdiv := sub_eq_zero.mp (t.resolve_right nz)
  linear_combination 2 * hdiv

theorem Inclusion.grade (e : Inclusion V W) (n : ℤ) {a : A} (ha : a ∈ V.grading n) :
    e.f a ∈ W.grading n := by
  rw [Deform.grading_eq_L_zero_eigenspace, Module.End.mem_eigenspace_iff,
    ← e.hom.map_L e.conformal, V.L_zero_grading _ ha, map_smul]

abbrev ExtendsFixed (g : Aut V) (W : VertexOperatorAlgebra B) :=
  Inclusion (orbifoldVOA (Subgroup.zpowers g)) W

theorem preserve {g : Aut V} (e : ExtendsFixed g W) (nz : W.vacuum ≠ 0) :
    W.centralCharge = V.centralCharge :=
  (e.charge nz).trans (orbifoldVOA_centralCharge _)

theorem nontrivial_order {g : Aut V} (ne : g ≠ 1) (pos : 0 < orderOf g) :
    2 ≤ orderOf g := by
  have h : orderOf g ≠ 1 := fun h => ne (orderOf_eq_one_iff.mp h)
  omega

theorem fixed_mem (g : Aut V) {a : A} (h : g a = a) :
    a ∈ (orbifold (Subgroup.zpowers g)).carrier := by
  let S : Subgroup (Aut V) :=
    { carrier := {f | f a = a}
      mul_mem' := fun {f j} hf hj => show f (j a) = a by rw [show j a = a from hj]; exact hf
      one_mem' := rfl
      inv_mem' := fun {f} hf => (f.toLinearEquiv.symm_apply_eq).mpr (Eq.symm hf) }
  have hs : Subgroup.zpowers g ≤ S := (Subgroup.zpowers_le).mpr h
  exact fun _ hf => hs hf

theorem fixed_survives {g : Aut V} (e : ExtendsFixed g W) {a : A}
    (ha : a ∈ V.grading 1) (ne : a ≠ 0) (fix : g a = a) :
    W.grading 1 ≠ ⊥ := by
  let x : (orbifold (Subgroup.zpowers g)).carrier := ⟨a, fixed_mem g fix⟩
  have hx : e.f x ∈ W.grading 1 := e.grade 1 (a := x) ha
  intro hz
  rw [hz, Submodule.mem_bot] at hx
  exact ne (congrArg Subtype.val (e.inj (hx.trans (map_zero e.f).symm)))

theorem order_two_negates {g : Aut V} (e : ExtendsFixed g W) (z : W.grading 1 = ⊥)
    (sq : g * g = 1) {a : A} (ha : a ∈ V.grading 1) : g a = -a := by
  have ga : g a ∈ V.grading 1 := g.map_grading ha
  have h : g (g a + a) = g a + a := by
    rw [map_add]
    have gg : g (g a) = a := congrArg (fun f : Aut V => f a) sq
    exact (congrArg (· + g a) gg).trans (add_comm a (g a))
  apply eq_neg_of_add_eq_zero_left
  by_contra ne
  exact fixed_survives e ((V.grading 1).add_mem ga ha) ne h z

#print axioms preserve
#print axioms nontrivial_order
#print axioms fixed_survives
#print axioms order_two_negates
end MonsterRoute
