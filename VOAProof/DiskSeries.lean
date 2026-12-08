import ThermalSeries
import ShiftSides
import Mathlib.RingTheory.PowerSeries.Order

/-! The scalar ring for elimination. Specialize at a positive
temperature, or keep the formal coefficients at the origin. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries

def disk (N : ℕ) : Subalgebra ℂ Series where
  carrier := {f | ∀ x : ℝ, 0 < x → ∃ a, reads (nome N x) f a}
  add_mem' := by
    intro f g h k x hx
    obtain ⟨a,t⟩ := h x hx
    obtain ⟨b,u⟩ := k x hx
    exact ⟨_,t.add u⟩
  mul_mem' := by
    intro f g h k x hx
    obtain ⟨a,t⟩ := h x hx
    obtain ⟨b,u⟩ := k x hx
    exact ⟨_,t.mul u⟩
  algebraMap_mem' c := fun x _ => ⟨c,reads.const _ c⟩

variable {N : ℕ} {x : ℝ} (hx : 0 < x)

def valueAt (hx : 0 < x) (f : disk N) := (f.property x hx).choose

theorem at_reads (f : disk N) : reads (nome N x) f.val (valueAt hx f) :=
  (f.property x hx).choose_spec

def evaluate (N : ℕ) {x : ℝ} (hx : 0 < x) : disk N →ₐ[ℂ] ℂ where
  toFun := valueAt hx
  map_one' := HasSum.unique (at_reads hx _) (reads.one _)
  map_zero' := HasSum.unique (at_reads hx _) (reads.zero _)
  map_add' f g := HasSum.unique (at_reads hx _) ((at_reads hx f).add (at_reads hx g))
  map_mul' f g := HasSum.unique (at_reads hx _) ((at_reads hx f).mul (at_reads hx g))
  commutes' c := HasSum.unique (at_reads hx _) (reads.const _ c)

open Offset

def coefficient (r : Fin N) (m : ℕ) : disk N :=
  ⟨thermalSeries (left r) (right r) m,fun _ h => ⟨_,thermal_reads r.pos h _ _ rfl rfl m⟩⟩

theorem evaluate_coefficient (r : Fin N) (m : ℕ) :
    evaluate N hx (coefficient r m) = thermal (shift r) m x :=
  HasSum.unique (at_reads hx _) (thermal_reads r.pos hx _ _ rfl rfl m)

#print axioms evaluate_coefficient
end MonsterRoute.Heat
