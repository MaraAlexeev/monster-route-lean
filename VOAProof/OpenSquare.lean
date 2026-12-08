import TwoArrows

/-! Separate the order-six square into four small problems.
The first one can be checked before proposing either interior arrow.
The second needs only the first interior arrow, the third needs only
the second, and only the last couples the two. -/
noncomputable section
namespace MonsterRoute.Seeds.Six
open VOA Module Fractional.Column Pairing
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}
    {D : Rows C 6} {E : Old C W} {P : Pairing C} (F : Six D E P) (I : Interior D E)

def back (m : ℤ) : End ℂ A := (D.p 0).comp ((E.part F.ground).reflected P m)

def Outside : Prop := ∀ x, D.toBlocks.In 5 x →
  P.B (F.back 1 x) (F.back 1 x) = P.B (F.back (-1) x) (F.back (-1) x)

def Start : Prop := ∀ x, D.toBlocks.In 0 x →
  I.K.J 1 (E.arrow F.current (-1) x) = I.K.J (-1) (E.arrow F.current 1 x)

def Middle (P : Pairing C) (I : Interior D E) : Prop := ∀ x, D.toBlocks.In 2 x →
  P.B (I.K.J 1 x) (I.K.J 1 x) = P.B (I.K.J (-1) x) (I.K.J (-1) x)

def Across (I : Interior D E) : Prop := ∀ x, D.toBlocks.In 1 x →
  I.K.J 1 (I.K.J (-1) x) = I.K.J (-1) (I.K.J 1 x)

theorem start_at (m x) (h : D.toBlocks.In 0 x) :
    (F.forward I).full P m x = E.arrow F.current m x := by
  rw [Part.full,LinearMap.add_apply,(F.arrows I).reflected_zero _ 0 (by unfold frontSix;decide) _ h,
    add_zero]
  have n : ¬ interior 0 := by unfold interior;decide
  change (E.arrow F.current m + I.K.J m) x = _
  rw [LinearMap.add_apply,Arrows.transport (K := I.K),LieRing.of_associative_ring_bracket,
    LinearMap.neg_apply,LinearMap.sub_apply,End.mul_apply,End.mul_apply,I.off _ n _ h,
    I.off _ n _ (D.neutral C.w C.supplied _ _ h _),map_zero,sub_self,neg_zero,add_zero]

theorem inside_at (m i) (a : interior i) (x) (h : D.toBlocks.In i x) :
    (F.forward I).full P m x = I.K.J m x := by
  have t : frontSix i ∧ i ≠ 0 := (by unfold interior frontSix;decide : ∀ j, interior j → frontSix j ∧ j ≠ 0) i a
  rw [Part.full,LinearMap.add_apply,(F.arrows I).reflected_zero _ _ t.1 _ h,add_zero]
  change (E.arrow F.current m + I.K.J m) x = _
  rw [LinearMap.add_apply,F.vacuum_off i t.2 _ h,zero_add]

theorem outside_at (m x) (h : D.toBlocks.In 5 x) :
    (F.forward I).full P m x = F.back m x := by
  apply P.ext
  intro y
  have move := (F.arrows I).full_moves m _ x h
  change D.p 0 ((F.forward I).full P m x) = _ at move
  rw [← move,F.pair,neg_zero,Part.skew,F.start_at I _ _ (D.same _ _),
    back,LinearMap.comp_apply,F.pair,neg_zero,Part.reflected_at]
  rfl

private theorem scalar (K : Part C) (x y) :
    P.B (defect P K x) y = P.B (K.full P 1 x) (K.full P 1 y) -
      P.B (K.full P (-1) x) (K.full P (-1) y) := by
  rw [defect,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    map_sub,LinearMap.sub_apply,K.skew P 1 (K.full P (-1) x),
    K.skew P (-1) (K.full P 1 x),neg_neg,neg_sub_neg]

theorem diagonal (i : ZMod 6) (e : -(i+2) = i) :
    (∀ x, D.toBlocks.In i x → defect P (F.forward I) x = 0) ↔
    (∀ x, D.toBlocks.In i x → P.B (defect P (F.forward I) x) x = 0) := by
  refine ⟨fun t x h => by rw [t x h,map_zero,LinearMap.zero_apply],fun t x h => ?_⟩
  apply P.detects
  intro y
  have k := F.pair (i+2) (defect P (F.forward I) x) y
  rw [(F.arrows I).second _ _ h,e] at k
  rw [k]
  have p := t _ ((row D.toBlocks i).add_mem h (D.same i y))
  simp only [map_add,LinearMap.add_apply] at p
  rw [t x h,t _ (D.same _ _),
    symmetric_defect P (F.forward I) (D.p i y),P.sym (D.p i y)] at p
  linear_combination p / 2

theorem split_square :
    F.Square I ↔ F.Outside ∧ F.Start I ∧ Middle P I ∧ Across I := by
  let K := F.forward I
  let Z := fun i => ∀ x, D.toBlocks.In i x → defect P K x = 0
  have z5 : Z 5 ↔ F.Outside := by
    rw [show Z 5 = _ from propext (F.diagonal I 5 (by decide))]
    exact forall_congr' fun x => imp_congr_right fun h => by
      rw [scalar,F.outside_at I _ _ h,F.outside_at I _ _ h,sub_eq_zero]
  have z2 : Z 2 ↔ Middle P I := by
    rw [show Z 2 = _ from propext (F.diagonal I 2 (by decide))]
    exact forall_congr' fun x => imp_congr_right fun h => by
      rw [scalar,F.inside_at I _ 2 (Or.inr rfl) _ h,F.inside_at I _ 2 (Or.inr rfl) _ h,sub_eq_zero]
  have z0 : Z 0 ↔ F.Start I := by
    unfold Z Start
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro hx
    change defect P (F.forward I) x = 0 ↔ _
    rw [defect,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
      F.inside_at I _ 1 (Or.inl rfl) _ ((F.arrows I).full_moves _ 0 _ hx),
      F.inside_at I _ 1 (Or.inl rfl) _ ((F.arrows I).full_moves _ 0 _ hx),
      F.start_at I _ _ hx,F.start_at I _ _ hx,sub_eq_zero]
  have z1 : Z 1 ↔ Across I := by
    unfold Z Across
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro hx
    change defect P (F.forward I) x = 0 ↔ _
    rw [defect,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
      F.inside_at I _ 2 (Or.inr rfl) _ ((F.arrows I).full_moves _ 1 _ hx),
      F.inside_at I _ 2 (Or.inr rfl) _ ((F.arrows I).full_moves _ 1 _ hx),
      F.inside_at I _ 1 (Or.inl rfl) _ hx,F.inside_at I _ 1 (Or.inl rfl) _ hx,sub_eq_zero]
  rw [← z0,← z1,← z2,← z5]
  constructor
  · exact fun t => ⟨t _ (by unfold testSix;decide),t _ (by unfold testSix;decide),
      t _ (by unfold testSix;decide),t _ (by unfold testSix;decide)⟩
  rintro ⟨a,b,c,d⟩ i h
  have t : ∀ j, testSix j → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5 := by unfold testSix;decide
  rcases t i h with rfl|rfl|rfl|rfl
  · exact b
  · exact d
  · exact c
  · exact a

#print axioms split_square
end MonsterRoute.Seeds.Six
