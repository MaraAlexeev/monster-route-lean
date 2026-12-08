import SourceAxis
import CellModels
import ColumnComplete

/-! Only ordinary comparisons on the two original algebras are needed.
The moving cells, the scalars of the returns and the twist support are derived. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.PowerSectors.Desc.ReturnGrid.Column
open VOA VOA.VertexOperatorAlgebra Products Fractional Canonical OppositeTensor
open Fractional.Recovery
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {n : ℕ} [NeZero n] {e : ExtendsFixed g W} {j : Fin n}
    {T : ReturnGrid e n} (K : T.Column j) (sv : V.IsSimple)
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    {P Q : Phases C (Fin n)} {p : P.Onto} {q : Q.Onto} {R : Realization (fixedTheory g) C}
    {F : Phases.Axis P p R V} {L : Phases.Axis Q q R W}
    (H : SourceAxis F) (O : OldAxis T L)

include sv H O

theorem return_to_source (i : Fin n) :
    ∃ J : Channels.Arrow (Q.row q R (-i)) (K.actual i) (P.row p R j), J ≠ 0 := by
  let E := K.actualCells
  obtain ⟨J,h⟩ := Channels.restrict_arrow (T.rows i).Z.property (O.respects (-i)) (E.act i)
    (H.respects j) (Function.LeftInverse.injective (F.split.same j))
    (fun r x y => H.contains _ (by
      by_cases t : (T.rows i).Z.val r (L.split.put (-i) x) (E.input i y) = 0
      · change (T.rows i).Z.val r (L.split.put (-i) x) (E.input i y) ∈ _
        rw [t];exact zero_mem _
      exact (E.support O _ _ (neg_add_cancel i) r x y t).1))
  refine ⟨J,fun z => ?_⟩
  obtain ⟨r,x,y,_,ne⟩ := E.sample O K sv _ _ (neg_add_cancel i)
  apply ne
  refine (h r x y).symm.trans ?_
  rw [z]
  exact map_zero _

theorem moving_of_axes (full : R.Full) (simples : R.Simples) (c : C2Cofinite (fixedTheory g)) :
    K.MovingPairs := by
  have ex (i : Fin n) : ∃ X : C, ∃ a : HasInverse X,
      ∃ d : (R.model X a).carrier ≃ₗ[ℂ] T.cell j i,
        Channels.Respects (R.model X a).isMod (fixedRow (T.rows i).X T.pos)
          ((T.cell j i).subtype.comp d.toLinearMap) := by
    obtain ⟨J,nz⟩ := K.return_to_source sv H O i
    obtain ⟨X,a,d,r⟩ := Realization.model_of_arrow simples full (K.simple i)
      (Q.invertible q (-i)) (P.invertible p j) J nz
    exact ⟨X,a,d,fun u k x => congrArg (T.cell j i).subtype (r u k x)⟩
  choose X a d r using ex
  exact K.moving_of_cells O X a ⟨d,r⟩ sv full c

#print axioms return_to_source
#print axioms moving_of_axes
end MonsterRoute.PowerSectors.Desc.ReturnGrid.Column
