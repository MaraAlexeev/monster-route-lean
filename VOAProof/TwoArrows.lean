import MirrorSquare
import VacuumArrow

/-! Order six. The old neutral action supplies the first arrow.
Negative transposition supplies the last three. The remaining
moving input acts only from row 1 to 2 and from row 2 to 3. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.Reconstruction Module Fractional.Column Pairing
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}

def interior (i : ZMod 6) := i = 1 ∨ i = 2

structure Six (D : Rows C 6) (E : Old C W) (P : Pairing C) where
  pair : ∀ i x y, P.B (D.p i x) y = P.B x (D.p (-i) y)
  off : ∀ i, i ≠ 0 → ∀ x, D.toBlocks.In i x → E.q x = 0
  stable : ∀ u n y, D.toBlocks.In 1 y → D.toBlocks.In 1 (E.M.act u n y)
  old : ∀ a ∈ U, ∃ u v l, E.M.YM u = a ∧ P.Mirrors a (E.M.YM v) l
  current : A
  first : D.toBlocks.In 1 current
  ground : E.Ground current

/-- The two new maps are packaged in one operator supported on the
two interior source rows. All its other modes are forced by primarity. -/
structure Interior (D : Rows C 6) (E : Old C W) where
  K : Pairing.Part C
  shift : ∀ i x, D.toBlocks.In i x → D.toBlocks.In (i+1) (K.J 1 x)
  live : ∀ i, interior i → ∃ x, D.toBlocks.In i x ∧ K.J 1 x ≠ 0
  off : ∀ i, ¬ interior i → ∀ x, D.toBlocks.In i x → K.J 1 x = 0
  local_old : ∀ u, Local (E.M.YM u) K.field

namespace Six
variable {D : Rows C 6} {E : Old C W} {P : Pairing C}
    (F : Six D E P) (I : Interior D E)

def forward : Pairing.Part C where
  J := fun m => E.arrow F.current m + I.K.J m
  primary := fun k m => by rw [lie_add,E.primary F.ground,I.K.primary,smul_add]

theorem vacuum_off (i) (n : i ≠ 0) (x) (h : D.toBlocks.In i x) (m) :
    E.arrow F.current m x = 0 := by
  rw [Old.arrow,LinearMap.comp_apply,F.off i n x h,map_zero]

theorem vacuum_live : ∃ x, D.toBlocks.In 0 x ∧ E.arrow F.current 1 x ≠ 0 := by
  by_contra! no
  apply E.live F.ground
  apply LinearMap.ext
  intro x
  change E.arrow F.current 1 x = 0
  refine D.toBlocks.total_of_add x (fun y => E.arrow F.current 1 y = 0)
    (fun _ _ a b => by rw [map_add,a,b,add_zero]) (fun i => ?_)
  by_cases e : i = 0
  · subst i
    exact no _ (D.same _ _)
  exact F.vacuum_off _ e _ (D.same _ _) _

theorem local_forward (u) : Local (E.M.YM u) (F.forward I).field :=
  VOA.Local.symm (Reconstruction.Local.add_left (E.old_local F.ground u).symm (I.local_old u).symm)

theorem arrows : Arrows D P (F.forward I) frontSix where
  pair := F.pair
  flip := flip_six
  shift := by
    intro i x h
    change D.toBlocks.In (i+1) ((E.arrow F.current 1 + I.K.J 1) x)
    rw [LinearMap.add_apply]
    refine (row D.toBlocks (i+1)).add_mem ?_ (I.shift i x h)
    by_cases e : i = 0
    · rw [e,zero_add]
      exact E.lands (row D.toBlocks 1) F.first F.stable _ _
    rw [F.vacuum_off i e x h]
    exact Submodule.zero_mem _
  live := by
    intro i m
    have split : ∀ j, frontSix j → j = 0 ∨ (j ≠ 0 ∧ interior j) := by
      unfold frontSix interior
      decide
    rcases split i m with rfl|⟨e,k⟩
    · obtain ⟨x,h,n⟩ := F.vacuum_live
      refine ⟨x,h,?_⟩
      change (E.arrow F.current 1 + I.K.J 1) x ≠ 0
      rw [LinearMap.add_apply,I.off _ (by unfold interior;decide) x h,add_zero]
      exact n
    obtain ⟨x,h,n⟩ := I.live i k
    refine ⟨x,h,?_⟩
    change (E.arrow F.current 1 + I.K.J 1) x ≠ 0
    rw [LinearMap.add_apply,F.vacuum_off i e x h,zero_add]
    exact n
  off := by
    intro i m x h
    have split : ∀ j, ¬ frontSix j → j ≠ 0 ∧ ¬ interior j := by
      unfold frontSix interior
      decide
    change (E.arrow F.current 1 + I.K.J 1) x = 0
    rw [LinearMap.add_apply,F.vacuum_off _ (split i m).1 _ h,I.off _ (split i m).2 _ h,add_zero]
  locality := by
    intro a m
    obtain ⟨u,v,l,rfl,p⟩ := F.old a m
    exact ⟨F.local_forward I u,_,l,p,F.local_forward I v⟩

def Square : Prop := ∀ i, testSix i → ∀ x, D.toBlocks.In i x → defect P (F.forward I) x = 0

def adjacent (h : F.Square I) : Adjacent D := six (F.arrows I) h

theorem first_current (h : F.Square I) :
    C.moving (F.adjacent I h).R 0 vac = F.current := by
  let K := F.forward I
  change C.J (K.full P 1) (-1) vac = _
  rw [C.recover (K.primary_full P),Part.full,LinearMap.add_apply,
    (F.arrows I).reflected_zero (-1) 0 (by unfold frontSix;decide) _ D.unit,add_zero]
  change (E.arrow F.current (-1) + I.K.J (-1)) vac = _
  rw [LinearMap.add_apply,E.creates]
  have z : I.K.J (-1) vac = 0 := by
    have n : ¬ interior 0 := by unfold interior;decide
    rw [← C.recover I.K.primary,Stress.J,LieRing.of_associative_ring_bracket,LinearMap.neg_apply,
      LinearMap.sub_apply,End.mul_apply,End.mul_apply,I.off _ n _ D.unit,
      I.off _ n _ (D.neutral C.w C.supplied _ _ D.unit (-1)),map_zero,sub_self,neg_zero]
  rw [z,add_zero]

#print axioms adjacent
#print axioms first_current
end Six
end MonsterRoute.Seeds
