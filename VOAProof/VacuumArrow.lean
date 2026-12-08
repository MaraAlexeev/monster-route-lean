import MirrorField
import VOA.Moonshine.SkewIntertwiner

/-! The first arrow requires no new intertwiner. Construct it on
the whole sum by projecting onto the old algebra, then applying
its skew action on the given primary current. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.SkewIntertwiner Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B}

structure Old (C : Stress U vac T) (W : VertexOperatorAlgebra B) where
  M : WeakModule W A
  w : C.w = M.YM W.conformalVector
  q : A →ₗ[ℂ] B
  unit : q vac = W.vacuum
  act : ∀ u n x, q (M.act u n x) = W.smul u n (q x)

namespace Old
variable (E : Old C W)
structure Ground (x : A) : Prop where
  live : x ≠ 0
  energy : E.M.act W.conformalVector 1 x = x
  primary : ∀ i : ℕ, 2 ≤ i → E.M.act W.conformalVector i x = 0

variable {x : A}

def arrow (x : A) (m : ℤ) : End ℂ A := (wModeLin E.M x m).comp E.q

theorem primary (h : E.Ground x) (k p : ℤ) :
    ⁅C.L k,E.arrow x p⁆ = -(p:ℂ) • E.arrow x (k+p) := by
  apply LinearMap.ext
  intro y
  rw [LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    LinearMap.smul_apply,Stress.L,E.w]
  change E.M.act W.conformalVector (k+1) (wMode E.M x p (E.q y)) -
    wMode E.M x p (E.q (E.M.act W.conformalVector (k+1) y)) =
      -(p:ℂ) • wMode E.M x (k+p) (E.q y)
  rw [E.act,wMode_comm E.M W.conformalVector (k+1) x p (E.q y) 2 h.primary,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.cast_zero,Nat.cast_one,sub_zero,h.energy,gBinom_zero,one_smul]
  change wMode E.M (Lm1 E.M x) (k+1+p) (E.q y) + _ = _
  rw [wMode_Lm1,show k+1+p-1 = k+p by ring,show gBinom (k+1) 1 = ((k+1:ℤ):ℂ) by simp [gBinom]]
  push_cast
  module

def part (h : E.Ground x) : Pairing.Part C := ⟨E.arrow x,E.primary h⟩

theorem creates (x) : E.arrow x (-1) vac = x := by
  rw [arrow,LinearMap.comp_apply,E.unit]
  change Wsk E.M x 0 W.vacuum = _
  simp [Wsk_vacuum]

theorem live (h : E.Ground x) : E.arrow x 1 ≠ 0 := by
  intro z
  have e := C.recover (E.primary h) (-1)
  rw [z,Stress.J,lie_zero,neg_zero] at e
  exact h.live ((E.creates x).symm.trans (by rw [← e];rfl))

theorem old_local (h : E.Ground x) (u : B) : Local (E.M.YM u) (E.part h).field := by
  obtain ⟨n,z⟩ := Wsk_local E.M u x
  let f := bracketDist (E.M.YM u) (E.part h).field
  let g := wBracket E.M u x
  have all (j : ℕ) (p q : ℤ) (y) : mulBySubPow j f p q y = mulBySubPow j g p q (E.q y) := by
    induction j generalizing p q with
    | zero =>
      change bracketDist _ _ p q y = wBracket _ _ _ p q (E.q y)
      rw [bracketDist_apply,wBracket,LinearMap.sub_apply,LinearMap.sub_apply,End.mul_apply,
        End.mul_apply,LinearMap.comp_apply,LinearMap.comp_apply]
      have e : E.q (E.M.YM u p y) = W.Y u p (E.q y) := by
        have a := E.act u (-p-1) y
        rw [WeakModule.act_def,PreVertexAlgebra.smul_def,mode_apply,mode_apply,show -(-p-1)-1 = p by ring] at a
        exact a
      change _ - Wsk E.M x q (E.q (E.M.YM u p y)) = _
      rw [e]
      rfl
    | succ j ih =>
      rw [mulBySubPow_succ,LinearMap.comp_apply,mulBySubPow_succ,LinearMap.comp_apply,mulBySub_apply,mulBySub_apply,
        LinearMap.sub_apply,LinearMap.sub_apply,ih,ih]
  refine ⟨n,?_⟩
  apply FormalDist₂.ext
  intro p q
  apply LinearMap.ext
  intro y
  exact (all n p q y).trans (by unfold g;rw [z];rfl)

theorem lands (S : Submodule ℂ A) (m : x ∈ S)
    (stable : ∀ u n y, y ∈ S → E.M.act u n y ∈ S) (p y) : E.arrow x p y ∈ S := by
  have powers (i : ℕ) (v) (h : v ∈ S) : (Lm1 E.M ^ i) v ∈ S := by
    induction i with
    | zero => exact h
    | succ i ih => rw [pow_succ',End.mul_apply];exact stable W.conformalVector 0 _ ih
  change (∑ᶠ i : ℕ, wTerm E.M x p (E.q y) i) ∈ S
  by_cases f : (Function.support (wTerm E.M x p (E.q y))).Finite
  · rw [finsum_eq_sum_of_support_subset _ (s := f.toFinset) (by simp)]
    exact S.sum_mem (fun i _ => S.smul_mem _ (powers i _ (stable _ _ _ m)))
  rw [finsum_of_infinite_support f]
  exact S.zero_mem

#print axioms primary
#print axioms old_local
#print axioms live
#print axioms lands
end Old
end MonsterRoute.Seeds
