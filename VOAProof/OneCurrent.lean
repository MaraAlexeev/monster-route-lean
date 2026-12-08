import VOA.Core.VertexOperatorAlgebra

/-! For a primary current of weight one on any sum of Virasoro
modules, one operator commutator controls all self-commutators.
The use of every Virasoro mode in the primary equation is essential
to this argument. -/
noncomputable section
namespace MonsterRoute.Seeds
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
variable {A : Type} [AddCommGroup A] [Module ℂ A]

structure Current (L J : ℤ → End ℂ A) : Prop where
  primary : ∀ k p, ⁅L k,J p⁆ = -(p:ℂ) • J (k+p)
  one : ⁅J 1,J (-1)⁆ = 0

namespace Current
variable {L J : ℤ → End ℂ A} (H : Current L J)
include H

theorem transport (k p q : ℤ) :
    ⁅L k,⁅J p,J q⁆⁆ = -(p:ℂ) • ⁅J (k+p),J q⁆ - (q:ℂ) • ⁅J p,J (k+q)⁆ := by
  rw [LieRing.leibniz_lie,H.primary,H.primary]
  simp only [LieRing.of_associative_ring_bracket,smul_mul_assoc,mul_smul_comm]
  module

theorem minus (q : ℤ) : ⁅J (-1),J q⁆ = -⁅J 1,J (q-2)⁆ := by
  have e := H.transport (q-1) 1 (-1)
  rw [H.one,lie_zero,sub_add_cancel,show q-1+(-1) = q-2 by ring,← lie_skew (J q) (J (-1))] at e
  push_cast at e
  linear_combination (norm := module) -e

theorem step (p q : ℤ) :
    ⁅J (p+2),J (q-2)⁆ = ⁅J p,J q⁆ + (2:ℂ) • ⁅J 1,J (p+q-1)⁆ := by
  have e := congrArg (fun x => ⁅L (p+1),x⁆) (H.minus q)
  rw [lie_neg,H.transport,H.transport,H.minus,
    show p+1+(-1) = p by ring,show p+1+1 = p+2 by ring,
    show p+1+q-2 = p+q-1 by ring,show p+1+(q-2) = p+q-1 by ring] at e
  push_cast at e
  linear_combination (norm := module) -e

theorem zero (q : ℤ) : ⁅J 0,J q⁆ = 0 := by
  have z : ⁅J 0,J 2⁆ = 0 := by
    have e := H.step 0 2
    norm_num at e
    rw [← lie_skew (J 2) (J 0)] at e
    exact (smul_eq_zero.mp (show (2:ℂ) • ⁅J 0,J 2⁆ = 0 by rw [two_smul,← neg_eq_iff_add_eq_zero];exact e)).resolve_left (by norm_num)
  have t := H.transport (q-2) 0 2
  rw [z,lie_zero,sub_add_cancel] at t
  push_cast at t
  exact (smul_eq_zero.mp (show (2:ℂ) • ⁅J 0,J q⁆ = 0 by linear_combination (norm := module) t)).resolve_left (by norm_num)

theorem linear (p q : ℤ) : ⁅J p,J q⁆ = (p:ℂ) • ⁅J 1,J (p+q-1)⁆ := by
  let s := p+q
  let f (r : ℤ) := ⁅J r,J (s-r)⁆ - (r:ℂ) • ⁅J 1,J (s-1)⁆
  have per (r : ℤ) : f (r+2) = f r := by
    unfold f
    rw [show s-(r+2) = s-r-2 by ring,H.step,show r+(s-r) = s by ring]
    push_cast
    module
  have all (r k : ℤ) : f (r+2*k) = f r := by
    refine Int.inductionOn' k 0 (by simp) (fun i _ ih => ?_) (fun i _ ih => ?_)
    · rw [show r+2*(i+1) = r+2*i+2 by ring,per,ih]
    · rw [← per (r+2*(i-1)),show r+2*(i-1)+2 = r+2*i by ring,ih]
  have base : f (p%2) = 0 := by
    rcases show p%2 = 0 ∨ p%2 = 1 by omega with e|e
    · simp [e,f,H.zero]
    simp [e,f]
  have z : f p = 0 := by
    rw [show p = p%2+2*(p/2) by omega,all,base]
  unfold f s at z
  rw [show p+q-p = q by ring] at z
  exact sub_eq_zero.mp z

theorem all (p q : ℤ) : ⁅J p,J q⁆ = 0 := by
  rw [H.linear]
  by_cases z : p+q = 0
  · rw [z,zero_sub,H.one,smul_zero]
  have e : ((p:ℂ)+q) • ⁅J 1,J (p+q-1)⁆ = 0 := by
    rw [add_smul,← H.linear,add_comm p q,← H.linear,← lie_skew (J p) (J q),neg_add_cancel]
  rw [(smul_eq_zero.mp e).resolve_left (by exact_mod_cast z),smul_zero]

theorem commute (p q : ℤ) : Commute (J p) (J q) := sub_eq_zero.mp (H.all p q)

#print axioms commute
end Current
end MonsterRoute.Seeds
