import MirrorLine
import MirrorLift

/-! Apply the current reflection to the extension on ⟨(1,-1,2)⟩
and to just one ordinary module, on (1,0,1) + ⟨(1,-1,2)⟩.
The external input is the lattice extension and its two module
decompositions with the restricted factor actions. No automorphism,
root pair, identification of highest spaces or transport is assumed. -/
noncomputable section
namespace MonsterRoute.Reflection.Single
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A C M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup M] [Module ℂ M] {W : VertexOperatorAlgebra A} {U : VertexOperatorAlgebra C}
    {n : ℕ} [NeZero n]

/-- The exact charge t+2q in the coset tB+⟨A⟩ has these base labels.
See admissible for the equivalence with the lattice congruence description. -/
def label (n : ℕ) (t q : ℤ) : ZMod n × ZMod n := ((t:ZMod n)+(q:ZMod n),-(q:ZMod n))

abbrev parts (L : ZMod n × ZMod n → LWModule U) (t q : ℤ) := (L (label n t q)).carrier

abbrev StateStrip (L : ZMod n × ZMod n → LWModule U) (h : W.grading 1) :=
  StripModel (parts L 0) n 0 (fun k => mode (W.Y h.val) k)

abbrev OtherStrip (L : ZMod n × ZMod n → LWModule U) (h : W.grading 1)
    (X : OrdVModule W M) :=
  StripModel (parts L 1) n 1 (fun k => op X k h.val)

def embed (L : ZMod n × ZMod n → LWModule U) {h : W.grading 1}
    (E : StateStrip L h) (u : C ≃ₗ[ℂ] parts L 0 0) :=
  (E.put 0).comp u.toLinearMap

structure Coset (L : ZMod n × ZMod n → LWModule U) (W : VertexOperatorAlgebra A)
    (X : OrdVModule W M) where
  dual : W.SelfDual
  h : W.grading 1
  even : StateStrip L h
  odd : OtherStrip L h X
  unit : C ≃ₗ[ℂ] parts L 0 0
  adjoint : ∀ v k w, unit (U.smul v k w) = mode ((L (label n 0 0)).isMod.YM v) k (unit w)
  vacuum : embed L even unit U.vacuum = W.vacuum
  stress : embed L even unit U.conformalVector =
    W.conformalVector - (1/(4*(n:ℂ))) • W.smul h (-1) h
  states : ∀ q u k v, even.put q (mode ((L (label n 0 q)).isMod.YM u) k v) =
    W.smul (embed L even unit u) k (even.put q v)
  modules : ∀ q u k v, odd.put q (mode ((L (label n 1 q)).isMod.YM u) k v) =
    op X k (embed L even unit u) (odd.put q v)

namespace Coset
variable {L : ZMod n × ZMod n → LWModule U} {X : OrdVModule W M} (D : Coset L W X)

theorem state_peak (q : ℤ) (x : A) :
    HighestAt D.h 0 (exactCharge 0 q) 0 x ↔ x ∈ LinearMap.range (D.even.put q) := by
  rw [← D.even.exact_top]
  constructor
  · exact fun a i hi => (a i hi).1
  exact fun a i hi => ⟨a i hi,by simp only [ite_self,zero_smul];exact W.smul_zero_left _ _⟩

def core : Core D.h 0 U where
  put := embed L D.even D.unit
  inj := (D.even.inj 0).comp D.unit.injective
  image := by
    intro x
    have z := D.state_peak 0 x
    rw [show exactCharge 0 0 = 0 by norm_num [exactCharge]] at z
    rw [z]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨D.unit.symm v,by simp [embed]⟩
    · rintro ⟨v,rfl⟩
      exact ⟨D.unit v,rfl⟩
  vacuum := D.vacuum
  product := by
    intro v k w
    change D.even.put 0 (D.unit (U.smul v k w)) = _
    rw [D.adjoint,D.states]
    rfl
  stress := ⟨1/(4*(n:ℂ)),(0:ℂ),by rw [D.stress,zero_smul,sub_zero]⟩

def side (q : ℤ) : Copy D.core X (exactCharge 1 q) (L (label n 1 q)) where
  put := D.odd.put q
  inj := D.odd.inj q
  exact_range := D.odd.exact_top q
  act := D.modules q

def Fricke (L : ZMod n × ZMod n → LWModule U) : Prop :=
  (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥

theorem charged (low : Fricke L) :
    ∃ e : W.grading 1, e ≠ 0 ∧ ⁅D.h,e⁆ = (2:ℂ) • e := by
  have m : (L (label n 0 1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥ := by
    rw [show label n 0 1 = (1,-1) by unfold label;push_cast; simp]
    exact low
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m
  have live : D.even.put 1 v ≠ 0 := fun eq => nv ((D.even.inj 1) (eq.trans (map_zero _).symm))
  have peak := (D.state_peak 1 _).mpr ⟨v,rfl⟩
  rw [show exactCharge 0 1 = 2 by norm_num [exactCharge]] at peak
  have stress : D.core.put U.conformalVector = W.conformalVector -
      (1/(4*(n:ℂ))) • W.smul D.h (-1) D.h -
      (0:ℂ) • W.smul (0 : W.grading 1) (-1) (0 : W.grading 1) := by
    rw [zero_smul,sub_zero]
    exact D.stress
  have weight : W.smul (D.core.put U.conformalVector) 1 (D.even.put 1 v) =
      (1-1/(n:ℂ)) • D.even.put 1 v := by
    change W.smul (embed L D.even D.unit _) 1 _ = _
    rw [← D.states,(L (label n 0 1)).isMod.L0_weight _ v hv,map_smul]
  obtain ⟨e,_,ne,he,_⟩ := D.core.fricke_current (NeZero.pos n) stress live peak weight
  exact ⟨e,ne,he⟩

include D in
theorem two (quiet : U.grading 1 = ⊥) (low : Fricke L) :
    ∃ α : Inclusion U U, Function.Surjective α.f ∧
      Carries α (L (1,0)) (L (0,1)) ∧ Carries α (L (0,1)) (L (1,0)) := by
  obtain ⟨e,ne,he⟩ := D.charged low
  have hh := norm_nonzero D.core quiet e ne he
  have roots := root D.core quiet D.dual hh (spans D.even) e ne he
  have p := D.side 0
  have q := D.side (-1)
  rw [show exactCharge 1 0 = 1 by norm_num [exactCharge]] at p
  rw [show exactCharge 1 (-1) = -1 by norm_num [exactCharge]] at q
  simpa [label] using swap_generators roots p q

end Coset
#print axioms Coset.two
end MonsterRoute.Reflection.Single
end
