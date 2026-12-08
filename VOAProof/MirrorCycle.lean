import MirrorField
import SeedOperator

/-! Supply only one arrow in each opposite pair. Adjoints give
the other half, including primarity, locality and nonvanishing.
The quadratic check is needed on one row per orbit of i ↦ −i−2. -/
noncomputable section
namespace MonsterRoute.Seeds.Pairing
open VOA Module Fractional.Column
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A}
    {vac : A} {U : Set (FormalDist (End ℂ A))} {C : Stress U vac T}
    {N : ℕ} [NeZero N] {D : Rows C N} {P : Pairing C} {K : Part C}

structure Arrows (D : Rows C N) (P : Pairing C) (K : Part C) (front : ZMod N → Prop) : Prop where
  pair : ∀ i x y, P.B (D.p i x) y = P.B x (D.p (-i) y)
  flip : ∀ i, front (-i-1) ↔ ¬ front i
  shift : ∀ i x, D.toBlocks.In i x → D.toBlocks.In (i+1) (K.J 1 x)
  live : ∀ i, front i → ∃ x, D.toBlocks.In i x ∧ K.J 1 x ≠ 0
  off : ∀ i, ¬ front i → ∀ x, D.toBlocks.In i x → K.J 1 x = 0
  locality : ∀ a ∈ U, Local a K.field ∧ ∃ b l, P.Mirrors a b l ∧ Local b K.field

namespace Arrows
variable {front : ZMod N → Prop} (H : Arrows D P K front)
include H

omit H in
theorem transport (m : ℤ) : K.J m = -⁅mode C.w m,K.J 1⁆ :=
  (C.recover K.primary m).symm

theorem moves (m i x) (h : D.toBlocks.In i x) : D.toBlocks.In (i+1) (K.J m x) := by
  rw [transport (K := K) m,LieRing.of_associative_ring_bracket,LinearMap.neg_apply,LinearMap.sub_apply,
    End.mul_apply,End.mul_apply]
  exact (row D.toBlocks (i+1)).neg_mem ((row D.toBlocks (i+1)).sub_mem
    (D.neutral C.w C.supplied _ _ (H.shift i x h) m)
    (H.shift i _ (D.neutral C.w C.supplied i x h m)))

theorem zero (m i) (e : ¬ front i) (x) (h : D.toBlocks.In i x) : K.J m x = 0 := by
  rw [transport (K := K) m,LieRing.of_associative_ring_bracket,LinearMap.neg_apply,LinearMap.sub_apply,
    End.mul_apply,End.mul_apply,H.off i e x h,H.off i e _ (D.neutral C.w C.supplied i x h m)]
  simp

theorem pull (m i x) (h : D.toBlocks.In i x) (y) :
    P.B (K.reflected P m x) y = P.B (K.reflected P m x) (D.p (-(i+1)) y) := by
  have e : D.p (-i) (K.J (-m) y) = K.J (-m) (D.p (-(i+1)) y) := by
    refine D.toBlocks.total_of_add y (fun z => D.p (-i) (K.J (-m) z) = K.J (-m) (D.p (-(i+1)) z))
      (fun _ _ a b => by rw [map_add,map_add,map_add,map_add,a,b]) (fun j => ?_)
    have b := H.moves (-m) j _ (D.same j y)
    by_cases z : -(i+1) = j
    · subst j
      rw [D.same]
      rwa [show -(i+1)+1 = -i by abel] at b
    have q := D.other (-i) (j+1) (fun a => z (by rw [show -(i+1) = -i-1 by abel,a];abel))
      (K.J (-m) (D.p j y))
    rw [b] at q
    rw [D.other _ _ z,map_zero,q]
  have p := H.pair i x (K.J (-m) y)
  rw [h,e] at p
  rw [K.reflected_at,K.reflected_at,p]

theorem reflected_moves (m i x) (h : D.toBlocks.In i x) : D.toBlocks.In (i+1) (K.reflected P m x) := by
  apply P.ext
  intro y
  rw [H.pair,← H.pull m i x h]

theorem reflected_zero (m i) (e : front i) (x) (h : D.toBlocks.In i x) : K.reflected P m x = 0 := by
  have ne : ¬ front (-(i+1)) := by
    rw [show -(i+1) = -i-1 by abel,H.flip]
    exact not_not.mpr e
  apply P.detects
  intro y
  rw [H.pull m i x h,K.reflected_at,H.zero _ _ ne _ (D.same _ _),map_zero,neg_zero]

theorem full_moves (m i x) (h : D.toBlocks.In i x) : D.toBlocks.In (i+1) (K.full P m x) :=
  (row D.toBlocks (i+1)).add_mem (H.moves m i x h) (H.reflected_moves m i x h)

theorem full_live (i) : ∃ x, D.toBlocks.In i x ∧ K.full P 1 x ≠ 0 := by
  by_cases e : front i
  · obtain ⟨x,m,n⟩ := H.live i e
    exact ⟨x,m,by rw [Part.full,LinearMap.add_apply,H.reflected_zero _ _ e x m,add_zero];exact n⟩
  obtain ⟨y,my,n⟩ := H.live _ ((H.flip i).mpr e)
  by_contra! no
  have dead (z) (mz : D.toBlocks.In (-i-1) z) : K.J (-1) z = 0 := by
    apply P.detects
    intro x
    have m := H.moves (-1) _ _ mz
    rw [show -i-1+1 = -i by abel] at m
    have p := H.pair i x (K.J (-1) z)
    rw [m] at p
    have t := no (D.p i x) (D.same i x)
    rw [Part.full,LinearMap.add_apply,H.zero _ _ e _ (D.same i x),zero_add] at t
    have q := K.reflected_at P 1 (D.p i x) z
    rw [t,map_zero,LinearMap.zero_apply,p,P.sym] at q
    exact neg_eq_zero.mp q.symm
  have t := DFunLike.congr_fun (K.primary 2 (-1)) y
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    dead _ my,dead (C.L 2 y) (D.neutral C.w C.supplied _ _ my 3),map_zero,sub_self,
    show (2:ℤ)+(-1) = 1 by decide] at t
  exact n (by simpa using t.symm)

#print axioms full_live
end Arrows
end MonsterRoute.Seeds.Pairing
