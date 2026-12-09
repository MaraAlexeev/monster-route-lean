import MirrorTransport
import MirrorPointedTests
import MirrorChooseOrdinary

/-! Pull a coherent ordinary table back to one line and its
translates, using arbitrary ordinary module identifications. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA Channels Gluing
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 17000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G] {L : G → LWModule U}
    (D : OrdinaryArrows L)

private def baseUnit {P : LWModule U} {x : G} (e : x=0) (p : Equ P (L x)) : A ≃ₗ[ℂ] P.carrier := by
  subst x
  exact D.unit.trans p.toLinearEquiv.symm

private theorem baseLeft {P Q : LWModule U} {x y : G}
    (e : x=0) (p : Equ P (L x)) (q : Equ Q (L y)) (a : x+y=y) :
    LeftAt (P := P) (Q := Q) (baseUnit D e p) (back p q q (D.op x y y a)) := by
  subst x
  intro k u v
  apply q.toLinearEquiv.injective
  rw [back_read]
  refine Eq.trans ?_ (q.map_act u k v).symm
  change (D.op 0 y y _).1 _ (p.toLinearEquiv (p.toLinearEquiv.symm (D.unit u))) _ = _
  rw [LinearEquiv.apply_symm_apply,D.left]
  rfl

private theorem baseRight {P Q : LWModule U} {x y : G}
    (e : x=0) (p : Equ P (L x)) (q : Equ Q (L y)) (a : y+x=y) :
    RightAt (P := P) (Q := Q) (baseUnit D e p) (back q p q (D.op y x y a)) := by
  subst x
  intro v
  obtain ⟨h,b⟩ := D.create y (q.toLinearEquiv v)
  have r : p.toLinearEquiv (baseUnit D rfl p U.vacuum) = D.unit U.vacuum :=
    p.toLinearEquiv.apply_symm_apply _
  constructor
  · apply q.toLinearEquiv.injective
    rw [back_read,r]
    exact h
  intro k hk
  apply q.toLinearEquiv.injective
  rw [back_read,r,map_zero]
  exact b k hk

variable {n : ℕ} {M : ℤ → ZMod n → LWModule U}

structure Placement (M : ℤ → ZMod n → LWModule U) (L : G → LWModule U) where
  atLabel : ℤ → ZMod n → G
  zero : atLabel 0 0 = 0
  add : ∀ t i j k, i+j=k → atLabel 0 i + atLabel t j = atLabel t k
  e : ∀ t i, Equ (M t i) (L (atLabel t i))

variable (E : Placement M L)

def listChoice : ListChoice M where
  unit := baseUnit D E.zero (E.e 0 0)
  op t i j l e := back (E.e 0 i) (E.e t j) (E.e t l) (D.op _ _ _ (E.add t i j l e))
  live _ _ _ _ _ := back_live _ _ _ _ (D.live _ _ _ _)
  left _ _ := baseLeft D E.zero _ _ _
  right _ := baseRight D E.zero _ _ _

variable {Z : Cocycle G Phase} (p : PointedTests D Z)
include p in
theorem list_swap (i j : ZMod n) :
    SwapTest (swapPhase Z (E.atLabel 0 i) (E.atLabel 0 j))
      ((listChoice D E).op 0 i j _ rfl) ((listChoice D E).op 0 j i _ (add_comm j i)) :=
  back_swap _ _ _ _ _ (D.live _ _ _ _) _ (p.skew _ _ _ _ _)

include p in
theorem list_value (su : StronglyRational U) (simple : ∀ t i, (M t i).IsIrreducibleLW)
    (t : ℤ) (i j k m z : ZMod n) (e : i+j=m) (f : i+(j+k)=z) (l : m+k=z) :
    Test (leftPhase Z (E.atLabel 0 i) (E.atLabel 0 j) (E.atLabel t k))
      ((listChoice D E).op t i (j+k) z f) ((listChoice D E).op t j k _ rfl)
      ((listChoice D E).op t m k z l) ((listChoice D E).op 0 i j m e) := by
  have w := p.exterior _ _ _ _ _ _ (E.add 0 i j m e) (E.add t j k _ rfl)
    (E.add t m k z l) (E.add t i (j+k) z f)
  have h := back_value (E.e 0 i) (E.e 0 j) (E.e t k) (E.e t z) (E.e t (j+k)) (E.e 0 m)
    _ _ _ _ _ w
  have inv (a : Phase) : scalar (-a) = (scalar a)⁻¹ := by
    change (a.toMul⁻¹).val = _
    simp [scalar]
  rw [leftPhase,inv]
  exact weighted_test _ _ _ _ (scalar_ne _) h su (simple _ _) (simple _ _) (simple _ _)
    (simple _ _) (simple _ _) ((listChoice D E).live _ _ _ _ _) ((listChoice D E).live _ _ _ _ _)

#print axioms list_swap
#print axioms list_value
end MonsterRoute.Reflection.Single.Series.Native
end
