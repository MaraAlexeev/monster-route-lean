import LatticeAut
import Fixed
import VOA.Moonshine.LatticeMorphRigid

namespace MonsterRoute
open VOA VOA.IntegralLattice VOA.CartanLattices VOA.LatGen VOA.Moonshine

def Comm {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A) :=
  ∀ x y : V.grading 1, ⁅x,y⁆ = 0

theorem leech_comm : Comm leechVOA := by
  let t := currentAction leechTheta
  have vanish (x : leechVOA.grading 1) (h : t x = x) : x = 0 := by
    have hf : leechTheta x = x := congrArg Subtype.val h
    have z := fixed_mem leechTheta hf
    have m : (⟨x.val,z⟩ : (orbifold (Subgroup.zpowers leechTheta)).carrier) ∈
        leechVOAPlus.grading 1 := x.property
    rw [leechVOAPlus_grading_one, Submodule.mem_bot] at m
    have v := congrArg Subtype.val m
    exact Subtype.ext v
  have neg (x : leechVOA.grading 1) : t x = -x := by
    have square : t (t x) = x :=
      Subtype.ext (congrArg (fun g : Aut leechVOA => g x) leechTheta_sq)
    exact eq_neg_of_add_eq_zero_left (vanish _ (by rw [map_add,square,add_comm]))
  intro x y
  apply vanish
  rw [t.map_lie, neg, neg, neg_lie, lie_neg, neg_neg]

theorem adjacent_noncomm (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
    (a b : L.carrier) (ha : L.form a a = 2) (hb : L.form b b = 2)
    (hab : L.form a b = -1) : ¬ Comm (latticeVOAGen L ev pd) := by
  have mem (c : L.carrier) (hc : L.form c c = 2) :
      latChargeGen L c ∈ (latticeVOAGen L ev pd).grading 1 := by
    have h := latChargeGen_mem_grading L c
    have hh : halfNorm L c = 1 := by rw [halfNorm,hc]; rfl
    rwa [hh] at h
  intro comm
  have h := congrArg Subtype.val (comm ⟨_,mem a ha⟩ ⟨_,mem b hb⟩)
  change (latticeVOAGen L ev pd).smul (latChargeGen L a) 0 (latChargeGen L b) = 0 at h
  have f := smul_latChargeGen L ev pd a b
  rw [hab,show -(-1:ℤ)-1 = 0 by decide,h] at f
  exact (smul_ne_zero (latticeCocycle_ne_zero L a b)
    (state_ne L one_ne_zero (a+b))) f.symm

def root (i : Fin 8) : Fin 3 → Fin 8 → ℤ :=
  fun k j => if k = 0 ∧ j = i then 1 else 0

theorem root_pair (i j : Fin 8) :
    (copies e8 3).form (root i) (root j) = CartanMatrix.E 8 i j := by
  change (∑ k : Fin 3, Matrix.toBilin' (CartanMatrix.E 8) (root i k) (root j k)) = _
  simp [Matrix.toBilin'_apply, root, Fin.sum_univ_three]

theorem start_noncomm : ¬ Comm (start 3) :=
  adjacent_noncomm (copies e8 3) (copies_even e8_even 3) (copies_pos e8_posDef 3) (root 0) (root 2)
    ((root_pair 0 0).trans (by decide)) ((root_pair 2 2).trans (by decide))
    ((root_pair 0 2).trans (by decide))

#print axioms start_noncomm
#print axioms leech_comm
end MonsterRoute
