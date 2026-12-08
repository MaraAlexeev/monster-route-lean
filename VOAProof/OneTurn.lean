import UniqueTwist
import HolomorphicZhu
import GluingRoute
import FiniteTraces

/-! One symmetry has at most one destination, throughout the graph.
This is a uniqueness assertion even when currents survive the move. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Involutions Quartic
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {X Y Z : Obj} {N : ℕ}

theorem one_twist (h : Good X) {g : Aut X.V} (pos : 0 < N) (per : g^N = 1)
    (s t : Sample g N) : Same s t :=
  Heat.unique_twist s t pos per h.2.1.c2Cofinite h.1 (Heat.holomorphic_dimension X.V h.2.1 h.2.2)

variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B} {g : Aut V}

theorem first_sample {e : ExtendsFixed g Y.V} (cy : Cyclic N e) :
    ∃ s : Sample g N, usesFirst s.twist Y := by
  obtain ⟨M,ad,mo,T,⟨ir,a,_,live,all⟩,p⟩ := first_present (Y := Y) cy
  have low : Bottom T ((a:ℂ)/N) := by
    intro v hv
    obtain ⟨k,rfl⟩ := all v hv
    rw [Complex.add_re,show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  exact ⟨{carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz},p⟩

theorem any_sample (h : Good X) {a : Aut X.V} {e : ExtendsFixed a Y.V}
    (cy : Cyclic N e) (t : Sample a N) : usesFirst t.twist Y := by
  obtain ⟨s,p⟩ := first_sample (Y := Y) cy
  have per : a^N = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  exact use_of_same (one_twist h (by have := cy.1; omega) per s t) p

theorem one_turn (h : Good X) {a : Aut X.V} (hy : Good Y) (hz : Good Z)
    {e : ExtendsFixed a Y.V} {f : ExtendsFixed a Z.V} (cy : Cyclic N e) (cz : Cyclic N f) :
    point Y = point Z := by
  obtain ⟨s,p⟩ := first_sample (Y := Y) cy
  exact unique_for_first s.twist hy hz p (any_sample h (Y := Z) cz s)

def has_move (g : Aut V) : Prop :=
  ∃ Y : Obj, Good Y ∧ ∃ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e

/-- One reference per realized symmetry suffices. It may be any
lowest irreducible twist. No trace matching hypothesis is needed. -/
def OneReference : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → has_move g →
    ∃ s : Sample g (orderOf g), fits s leechVOA ∨ CircleFields s

theorem gluing_of_one (h : OneReference) (K : ℕ) : GluingCases K := by
  intro g bound off s Y hy edge _
  obtain ⟨t,p⟩ := h g bound off ⟨Y,hy,edge⟩
  have pos : 0 < orderOf g := by omega
  have eq := one_twist moon_good pos (pow_orderOf_eq_one g) s t
  exact ⟨t,readings_of_same pos (pow_orderOf_eq_one g) eq K,p⟩

theorem full_of_one {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications) (m : OneReference) : Goal G :=
  full_of_fields iso l (fun k _ => gluing_of_one m k)

#print axioms one_twist
#print axioms one_turn
#check one_turn
#print axioms full_of_one
#check full_of_one
end MonsterRoute.Canonical
