import ColumnLabels

/-! The genuine horizontal returns restrict to the proposed
ordinary models of the cells. Weight matching is automatic. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {P : Phases C (Fin n)} {p : P.Onto} {R : Realization (fixedTheory g) C}
    {L : Phases.Axis P p R W} {M : Fin n → LWModule (fixedTheory g)}

structure Cells (T : ReturnGrid e n) (j : Fin n) (M : Fin n → LWModule (fixedTheory g)) where
  equiv : ∀ i, (M i).carrier ≃ₗ[ℂ] T.cell j i
  act : ∀ i, Channels.Respects (M i).isMod (fixedRow (T.rows i).X T.pos)
    ((T.cell j i).subtype.comp (equiv i).toLinearMap)

namespace Cells
variable (E : Cells T j M) (O : OldAxis T L)

def input (i : Fin n) := (T.cell j i).subtype.comp (E.equiv i).toLinearMap
def output := (T.output j).comp (E.equiv 0).toLinearMap

theorem inj (i : Fin n) : Function.Injective (E.input i) :=
  Subtype.val_injective.comp (E.equiv i).injective

theorem output_inj : Function.Injective E.output :=
  (T.output_injective j).comp (E.equiv 0).injective

theorem weight (i : Fin n) (t x) : x ∈ (M i).isMod.weight t ↔
    (E.equiv i x).val ∈ (T.rows i).X.twist.weight t := by
  let Y := fixedRow (T.rows i).X T.pos
  change x ∈ (M i).isMod.weight t ↔ E.input i x ∈ Y.weight t
  have q := E.act i (fixedTheory g).conformalVector 1 x
  change E.input i _ = mode (Y.YM _) 1 (E.input i x) at q
  constructor
  · intro h
    exact eigenvector_mem_weight Y (q.symm.trans (by rw [(M i).isMod.L0_weight _ _ h,map_smul]))
  · intro h
    apply eigenvector_mem_weight
    apply E.inj i
    rw [map_smul]
    exact q.trans (Y.L0_weight _ _ h)

theorem output_act : Channels.Respects (M 0).isMod (fixedSource g) E.output := by
  intro u k x
  change vacuumMap (T.rows T.baseIndex).Z (E.input 0 _) =
    V.smul u.val k (vacuumMap (T.rows T.baseIndex).Z (E.input 0 x))
  rw [vacuum_commute]
  exact congrArg _ (E.act 0 u k x)

include O

theorem opposite {i k : Fin n} (q : i+k=0) (x : (P.row p R i).carrier) :
    L.split.put i x ∈ part T.z (T.a^k.val)⁻¹ := by
  rw [← T.root_neg,← eq_neg_of_add_eq_zero_left q]
  exact O.label _ _

theorem support (i k : Fin n) (q : i+k=0) (r : ℂ) (x : (P.row p R i).carrier) (y : (M k).carrier)
    (h : (T.rows k).Z.val r (L.split.put i x) (E.input k y) ≠ 0) :
    (T.rows k).Z.val r (L.split.put i x) (E.input k y) ∈ part g (Fractional.root n ^ j.val) ∧
      ∃ a : ℤ, r = (a:ℂ)/n := by
  have pr := Fractional.primitive T.pos
  exact (T.rows k).law.support _ (pow_ne_zero _ (pr.ne_zero T.pos.ne'))
    (by rw [pow_right_comm,pr.pow_eq_one,one_pow]) _ (opposite O q x) _
    (Module.End.mem_eigenspace_iff.mp (E.equiv k y).property) r h

theorem restrict (sv : V.IsSimple) (i k : Fin n) (q : i+k=0) :
    ∃ J : Channels.Arrow (P.row p R i) (M k) (M 0),
      ∀ r x y, E.output (J.val r x y) = (T.rows k).Z.val r (L.split.put i x) (E.input k y) := by
  refine Channels.restrict_arrow (T.rows k).Z.property (O.respects i) (E.act k)
    E.output_act E.output_inj (fun r x y => ?_)
  change (T.rows k).Z.val r (L.split.put i x) (E.input k y) ∈ LinearMap.range E.output
  by_cases h : (T.rows k).Z.val r (L.split.put i x) (E.input k y) = 0
  · rw [h];exact zero_mem _
  have t := (E.support O i k q r x y h).1
  rw [← T.output_range sv] at t
  obtain ⟨z,w⟩ := t
  exact ⟨(E.equiv 0).symm z,by simp [output];exact w⟩

theorem sample (K : T.Column j) (sv : V.IsSimple) (i k : Fin n) (q : i+k=0) :
    ∃ r x y, Channels.phase r = K.charge i ∧
      (T.rows k).Z.val r (L.split.put i x) (E.input k y) ≠ 0 := by
  obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (P.row p R i).realized
  obtain ⟨y,_,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M k).realized
  have u : L.split.put i x ≠ 0 := fun e => nx
    ((Function.LeftInverse.injective (L.split.same i)) (e.trans (map_zero _).symm))
  have v : E.input k y ≠ 0 := fun e => ny (E.inj k (e.trans (map_zero _).symm))
  obtain ⟨r,h⟩ := (T.rows k).law.live j _ (opposite O q x) u _ (E.equiv k y).property v
  obtain ⟨m,rfl⟩ := (E.support O i k q r x y h).2
  refine ⟨_,x,y,?_,h⟩
  have t := K.arrow_return sv k (E.equiv k y) (L.split.put i x) m
  rw [singles,LinearMap.comp_apply,avg_self T.pos (inv_ne_zero (T.nz k)) (opposite O q x)] at t
  have z : K.arrow T.baseIndex k m (L.split.put i x) (E.equiv k y) ≠ 0 :=
    fun e => h (t.symm.trans (by rw [e,map_zero]))
  have w : k = -i := eq_neg_of_add_eq_zero_right q
  subst k
  exact K.phase_num O i x (E.equiv _ y) m z

#print axioms restrict
#print axioms sample
end Cells
end MonsterRoute.PowerSectors.Desc.ReturnGrid
