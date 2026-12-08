import ColumnCells
import SimpleModels

/-! An ordinary presentation of the source algebra supplies
the invertible output for every single return. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {P : Phases C (Fin n)} {p : P.Onto} {R : Realization (fixedTheory g) C}

structure SourceAxis (F : Phases.Axis P p R V) : Prop where
  label : ∀ i x, F.split.put i x ∈ part g (Fractional.root n ^ i.val)
  unit : ∀ u, F.split.put 0 (F.base u) = u.val

variable {F : Phases.Axis P p R V} (H : SourceAxis F)
namespace SourceAxis
include H

theorem contains (x : A) (h : x ∈ part g (Fractional.root n ^ j.val)) :
    x ∈ LinearMap.range (F.split.put j) := by
  have pos : 0 < n := NeZero.pos _
  have pr := Fractional.primitive pos
  have nz := pow_ne_zero j.val (pr.ne_zero pos.ne')
  have rt (r : Fin n) : (Fractional.root n ^ r.val)^n = 1 := by
    rw [pow_right_comm,pr.pow_eq_one,one_pow]
  refine ⟨F.split.get j x,?_⟩
  conv_rhs => rw [← avg_self pos nz h,← F.split.total x]
  rw [map_sum,Finset.sum_eq_single j,avg_self pos nz (H.label _ _)]
  · intro k _ ne
    exact avg_other (rt j) nz (rt k)
      (fun e => ne (Fin.ext (pr.pow_inj k.isLt j.isLt e))) (H.label _ _)
  · simp

theorem respects (i : Fin n) :
    Channels.Respects (P.row p R i).isMod (fixedSource g) (F.split.put i) := by
  intro u k v
  have h : P.mul 0 i i (zero_add _) = (P.one.inv ▷ P.obj i) ≫ (λ_ _).hom := by
    rw [← P.left,← Category.assoc,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,
      Category.id_comp]
  have t := F.mul 0 i i (zero_add _) (F.base u) v k
  rw [H.unit,Phases.field,h] at t
  exact (congrArg (F.split.put i) (F.left (P.invertible p i) u k v)).symm.trans t.symm

#print axioms contains
#print axioms respects
end SourceAxis
end MonsterRoute.PowerSectors.Desc.ReturnGrid
