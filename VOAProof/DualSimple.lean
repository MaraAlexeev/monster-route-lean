import DualSeparation
import DualTwist

/-! An annihilator stable under the opposite modes is stable under
the original modes. The leading term is invertible and all corrections
have smaller weight. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

open Fractional
variable {g : Aut V} {n : ℕ} (T : TwistedModule g n M)

def ann (S : Submodule ℂ (RestrictedDual R)) : Submodule ℂ M where
  carrier := {x | ∀ f ∈ S, pair R f x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun hx hy f m => by rw [map_add,hx f m,hy f m,add_zero]
  smul_mem' := fun c _ hx f m => by rw [map_smul,hx f m,smul_zero]

variable [NeZero n] {S : Submodule ℂ (RestrictedDual R)}

omit [NeZero n] in
theorem ann_mode (adj : Adjoint V n T.YM (field R T) (pair R))
    (stable : ∀ u k f, f ∈ S → field R T u k f ∈ S)
    {x : M} (hx : x ∈ ann R S) (p : ℤ) (u : A) (hu : u ∈ V.grading p) (k : ℤ) :
    T.YM u k x ∈ ann R S := by
  intro f hf
  by_cases neg : p < 0
  · rw [V.positivity p neg,Submodule.mem_bot] at hu
    simp [hu]
  let m := (2*p-2)*n-k
  have eq := hx _ (stable u m f hf)
  rw [adj p u hu m (p.toNat+1) (by omega),sum_eq_single 0] at eq
  · rw [show H V 0 u = u by simp [H],show idx n p m 0 = k by unfold idx m;push_cast;ring] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by unfold negOnePow;split <;> norm_num)
  · intro a ha na
    rw [mem_range] at ha
    exact ann_mode adj stable hx (p-a) _ (grade hu a) _ f hf
  simp
termination_by (p+1).toNat
decreasing_by omega

theorem dual_simple (per : g^n = 1) (wt : R.weight = T.weight)
    (ir : ∀ Q : Submodule ℂ M, (∀ u k x, x ∈ Q → T.YM u k x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (S : Submodule ℂ (RestrictedDual R))
    (stable : ∀ u k f, f ∈ S → field R T u k f ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have closed (u k x) (hx : x ∈ ann R S) : T.YM u k x ∈ ann R S := by
    refine DoubleCover.by_grade V (fun u => T.YM u k x ∈ ann R S)
      (fun p y hy => ann_mode R T (adjoint R T per wt) stable hx p y hy k) ?_ u
    intro a b h t
    rw [map_add,Pi.add_apply,LinearMap.add_apply]
    exact Submodule.add_mem _ h t
  rcases ir _ closed with bot|top
  · right
    exact whole R S _ (stable V.conformalVector n) (energy_pair R T per wt)
      (fun x hx => by have m : x ∈ ann R S := hx; rwa [bot,Submodule.mem_bot] at m)
  left
  apply le_bot_iff.mp
  intro f hf
  apply separates R f 0
  intro x
  have h : x ∈ ann R S := by rw [top];trivial
  rw [h f hf,map_zero,LinearMap.zero_apply]

#print axioms dual_simple
end MonsterRoute.Opposite
end
