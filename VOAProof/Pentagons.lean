import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic

/-! A small finite calculation on five labeled points. The two-regular
simple graphs on five points are pentagons. Fixing one leaves five
others meeting it in two edges. -/
namespace MonsterRoute.Canonical.Kissing.Five
abbrev V := Fin 5
abbrev Graph := Finset (Finset V)
def edges : Graph := (Finset.univ : Finset V).powersetCard 2
def cycles := (edges.powersetCard 5).filter fun g =>
  ∀ i : V, (g.filter fun e => i ∈ e).card = 2
def base : Graph := {{0,1},{1,2},{2,3},{3,4},{4,0}}
def family := cycles.filter fun g => g = base ∨ (g ∩ base).card = 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem family_card : family.card = 6 := by decide +kernel


def pull (p : Equiv.Perm V) (g : Graph) : Graph :=
  edges.filter (fun t => t.image p ∈ g)

private def choices : List (Equiv.Perm V) :=
  [Equiv.refl V,
   (Equiv.refl V).trans (Equiv.swap 4 3),
   (Equiv.refl V).trans (Equiv.swap 3 2),
   ((Equiv.refl V).trans (Equiv.swap 3 2)).trans (Equiv.swap 4 2),
   ((Equiv.refl V).trans (Equiv.swap 4 2)).trans (Equiv.swap 2 3),
   (Equiv.refl V).trans (Equiv.swap 4 2),
   (Equiv.refl V).trans (Equiv.swap 2 1),
   ((Equiv.refl V).trans (Equiv.swap 2 1)).trans (Equiv.swap 4 3),
   ((Equiv.refl V).trans (Equiv.swap 2 1)).trans (Equiv.swap 3 1),
   (((Equiv.refl V).trans (Equiv.swap 2 1)).trans (Equiv.swap 4 1)).trans (Equiv.swap 1 3),
   ((Equiv.refl V).trans (Equiv.swap 3 1)).trans (Equiv.swap 1 2),
   (Equiv.refl V).trans (Equiv.swap 3 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem check_labels : ∀ g ∈ cycles, ∃ p ∈ choices, pull p g = base := by
  decide +kernel

theorem labels {g : Graph} (h : g ∈ cycles) : ∃ p, pull p g = base := by
  obtain ⟨p,_,e⟩ := check_labels g h
  exact ⟨p,e⟩

#print axioms family_card
#print axioms labels
end MonsterRoute.Canonical.Kissing.Five
