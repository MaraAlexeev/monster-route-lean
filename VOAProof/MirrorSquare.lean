import MirrorCycle

/-! The remaining square equations occur in opposite pairs.
For the order-six cycle, use arrows at 0,1,2 and check the
commutator only on rows 0,1,2,5. -/
noncomputable section
namespace MonsterRoute.Seeds.Pairing
open VOA Module Fractional.Column
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A}
    {vac : A} {U : Set (FormalDist (End ℂ A))} {C : Stress U vac T}
    {N : ℕ} [NeZero N] {D : Rows C N} {P : Pairing C} {K : Part C}

def defect (P : Pairing C) (K : Part C) := ⁅K.full P 1,K.full P (-1)⁆

theorem symmetric_defect (P : Pairing C) (K : Part C) (x y) :
    P.B (defect P K x) y = P.B x (defect P K y) := by
  simp only [defect,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
    End.mul_apply,map_sub]
  rw [K.skew,K.skew,K.skew,K.skew]
  simp only [neg_neg]

namespace Arrows
variable {front : ZMod N → Prop} (H : Arrows D P K front)
include H

theorem second (i x) (h : D.toBlocks.In i x) : D.toBlocks.In (i+2) (defect P K x) := by
  rw [defect,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    show i+2 = (i+1)+1 by ring]
  exact (row D.toBlocks _).sub_mem (H.full_moves _ _ _ (H.full_moves _ _ x h))
    (H.full_moves _ _ _ (H.full_moves _ _ x h))

theorem check (test : ZMod N → Prop) (cover : ∀ i, test i ∨ test (-(i+2)))
    (square : ∀ i, test i → ∀ x, D.toBlocks.In i x → defect P K x = 0) : defect P K = 0 := by
  apply LinearMap.ext
  intro x
  change defect P K x = 0
  refine D.toBlocks.total_of_add x (fun z => defect P K z = 0)
    (fun _ _ a b => by rw [map_add,a,b,add_zero]) (fun i => ?_)
  rcases cover i with z|z
  · exact square _ z _ (D.same _ _)
  apply P.detects
  intro y
  have m := H.pair (i+2) (defect P K (D.p i x)) y
  rw [H.second i _ (D.same i x),symmetric_defect P K (D.p i x) (D.p _ _),
    square _ z _ (D.same _ _),map_zero] at m
  exact m

def adjacent (test : ZMod N → Prop) (cover : ∀ i, test i ∨ test (-(i+2)))
    (square : ∀ i, test i → ∀ x, D.toBlocks.In i x → defect P K x = 0) : Adjacent D where
  R := K.full P 1
  grade := C.recover (K.primary_full P) 1
  shift := H.full_moves 1
  live := H.full_live
  primary := by
    intro k p
    rw [C.recover (K.primary_full P),C.recover (K.primary_full P),K.primary_full]
  cross := by
    intro a m
    obtain ⟨l,b,r,h,q⟩ := H.locality a m
    exact K.cross P h l q
  square := by rw [C.recover (K.primary_full P)];exact H.check test cover square
end Arrows

def frontSix (i : ZMod 6) := i.val < 3
def testSix (i : ZMod 6) := i.val < 3 ∨ i.val = 5
theorem flip_six : ∀ i, frontSix (-i-1) ↔ ¬ frontSix i := by
  unfold frontSix
  decide
theorem cover_six : ∀ i, testSix i ∨ testSix (-(i+2)) := by
  unfold testSix
  decide

def six {D : Rows C 6} (H : Arrows D P K frontSix)
    (square : ∀ i, testSix i → ∀ x, D.toBlocks.In i x → defect P K x = 0) : Adjacent D :=
  H.adjacent testSix cover_six square

#print axioms Arrows.adjacent
#print axioms six
end MonsterRoute.Seeds.Pairing
