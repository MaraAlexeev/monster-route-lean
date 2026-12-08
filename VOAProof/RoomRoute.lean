import RoomPair

/-! A concrete target for the remaining multiplication. For any realized
Fricke move the input below exists. Extending the specified actions to
projective fields with the stated conformal data is still open. -/
noncomputable section
namespace MonsterRoute.Oscillators
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Module Products Fractional Canonical Reflection Gluing
open PowerSectors PowerSectors.Desc MonsterRoute.Opposite
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {g : Aut VnatVOA} {n : ℕ} [NeZero n] {Y : Obj} {e : ExtendsFixed g Y.V}
    {T : ReturnGrid e n}

structure Input (e : ExtendsFixed g Y.V) (cy : Cyclic n e) where
  grid : ReturnGrid e n
  positive : PositiveRows grid
  forms : grid.MatchedForms
  inverse : Identification (grid.rows ⟨1,cy.1⟩).X (grid.rows (-⟨1,cy.1⟩)).X
  fit : FitsFricke grid forms ⟨1,cy.1⟩ inverse
  neutral : Neutral grid

theorem input_exists (hy : Good Y) (cy : Cyclic n e) (fr : Modular.fricke g) :
    Nonempty (Input e cy) := by
  obtain ⟨G,pos,m,I,h⟩ := realized_poles hy cy fr
  obtain ⟨P⟩ := neutral_exists G moon_good.2.1.simple cy.1
  exact ⟨⟨G,pos,m,I,h,P⟩⟩

def Input.Extends {cy : Cyclic n e} (R : Input e cy) : Prop :=
  ∃ (_fin : Fintype (glue n)) (D : Fields (glue n) (Room R.grid)) (C : Conformal D),
    OnRoom R.grid R.neutral D C ∧ Matches R.neutral D cy.1 R.forms R.inverse

theorem axis_of_room (hy : Good Y) (cy : Cyclic n e) (fr : Modular.fricke g)
    (R : Input e cy) (ok : R.Extends) :
    ∃ s : Sample g (orderOf g), Modular.axis_products s := by
  obtain ⟨fin,D,C,H,m⟩ := ok
  obtain ⟨pair⟩ := build_pair hy cy fr R.forms R.inverse R.fit H m
  exact give_summands H cy.1 cy.2.1 _ (pow_one g) pair

/-- One successful choice per symmetry suffices. -/
def RoomExtension (g : Aut VnatVOA) : Prop :=
  ∃ (Y : Obj) (_hy : Good Y) (e : ExtendsFixed g Y.V) (n : ℕ) (_nz : NeZero n)
    (cy : Cyclic n e) (R : Input e cy), R.Extends

theorem full_of_room {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : Quartic.FrameIdentifications)
    (fields : ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
      Modular.fricke g → RoomExtension g) : Goal G := by
  apply Modular.full_of_axis_products iso l
  intro g large off move fr
  obtain ⟨Y,hy,e,n,nz,cy,R,h⟩ := fields g large off move fr
  exact axis_of_room hy cy fr R h

#print axioms input_exists
#print axioms axis_of_room
#print axioms full_of_room
end MonsterRoute.Oscillators
end
