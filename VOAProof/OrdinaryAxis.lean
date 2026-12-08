import OrdinaryProduct
import LeechInput

/-! Transport the full set of old modes to the chosen ordinary models.
The categorical left unit fixes the normalization for every other
ordinary module, independently of the extension. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary.Lift
open VOA Products Fractional
universe v u
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V} {z : Aut H}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C] [Balanced C]
    {F : Image W C} {I : FixedCopy W z} {N : ℕ} [NeZero N]
    {R : Realization W C} {S : SimpleScalars C} {K : OrdinaryComparison R S}
    (M : F.Models K) (L : Lift F I) (per : z^N=1) (a : (L.pieces per).axis.Onto)


def row (i : ZMod N) : (((L.pieces per).axis).row a R i).carrier ≃ₗ[ℂ] (piece I i).V :=
  M.equiv (piece I i) (((L.pieces per).axis).invertible a i)

def split : Channels.Split (((L.pieces per).axis).row a R) V where
  put i := (put I i).f.comp (L.row M per a i).toLinearMap
  get i := (L.row M per a i).symm.toLinearMap.comp (get I per i).f
  same i x := by
    change (L.row M per a i).symm ((get I per i).f ((put I i).f (L.row M per a i x))) = x
    rw [same I per i _,LinearEquiv.symm_apply_apply]
  off i j ne x := by
    change (L.row M per a i).symm ((get I per i).f ((put I j).f (L.row M per a j x))) = 0
    rw [off I per i j ne,map_zero]
  total x := by
    change ∑ i, (put I i).f (L.row M per a i ((L.row M per a i).symm ((get I per i).f x))) = x
    simp only [LinearEquiv.apply_symm_apply]
    exact total I per x

def axis : Phases.Axis ((L.pieces per).axis) a R H where
  split := L.split M per a
  mul := by
    intro i j k p u v d
    have h := M.read (((L.pieces per).axis).invertible a i) (((L.pieces per).axis).invertible a j) (((L.pieces per).axis).invertible a k)
      (((L.pieces per).axis).mul i j k p) d u v
    exact (L.product per i j k p d (L.row M per a i u) (L.row M per a j v)).symm.trans
      (congrArg (put I k).f h.symm)
  base := (L.row M per a 0).symm.toLinearMap.comp (base I N).f
  vac := by
    change (put I 0).f (L.row M per a 0 ((L.row M per a 0).symm ((base I N).f W.vacuum))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact I.j.hom.map_vacuum
  stress := by
    change (put I 0).f (L.row M per a 0 ((L.row M per a 0).symm ((base I N).f W.conformalVector))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact I.j.conformal
  left := fun y => M.left (((L.pieces per).axis).invertible a 0) (base I N) ((L.pieces per).axis).one rfl y

theorem presents : (L.axis M per a).Marked z ∧
    (∀ u, (L.axis M per a).split.put 0 ((L.axis M per a).base u) = I.j.f u) ∧
    K.UnitLaw (L.axis M per a) := by
  refine ⟨⟨per,fun i x => (L.row M per a i x).property⟩,?_,
    fun y => M.ordinary (((L.pieces per).axis).invertible a 0) (base I N) ((L.pieces per).axis).one rfl y⟩
  intro u
  change (put I 0).f (L.row M per a 0 ((L.row M per a 0).symm ((base I N).f u))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

#print axioms presents
end MonsterRoute.OppositeTensor.Ordinary.Lift
