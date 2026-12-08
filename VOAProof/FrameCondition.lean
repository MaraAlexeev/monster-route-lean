import FrameEnergySum
import PositiveTurns

/-! In frame shape notation, all three numerical conditions for the
ordinary Leech construction follow from the absence of currents. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

open Lifts

/-- A virtual decomposition into full sets of roots of unity.
The excess over weight one is a positive integer divided by N. -/
def FrameCondition (g : Aut leechVOA) : Prop :=
  let n := orderOf g
  Free g ∧ ∃ (F : Frame leechVOA) (r : Axis → ℕ) (c : ℕ → ℤ) (b : ℕ),
    (∀ i, 0 < r i ∧ r i < n ∧ (F.b i).val ∈ g.twistedEigenspace n (r i)) ∧
    Represents n (fun f => ∑ i, f (r i)) c ∧
    (∑ d ∈ n.divisors, c d) = 0 ∧ (∑ d ∈ n.divisors, c d * (d:ℤ)) = 24 ∧
    0 < b ∧ -(∑ d ∈ n.divisors, (c d:ℂ)/d) = 24 * ((b:ℂ)/n)

theorem frame_condition {g : Aut leechVOA} (h : realized g) : FrameCondition g := by
  obtain ⟨free,F,r,a,ph,bal,gt⟩ := positive_of_realized h
  obtain ⟨Y,_,_,_,cy⟩ := h
  have pn := lt_trans zero_lt_one cy.1
  obtain ⟨ds,eq,_,div,_⟩ := whole_spectrum pn rfl free F r ph
  obtain ⟨c,rep⟩ := has_shape pn eq (fun d hd => (div d hd).2)
  obtain ⟨fix,dim,en⟩ := shape_data pn (fun i => (ph i).1) rep bal
  refine ⟨free,F,r,c,a-orderOf g,ph,rep,fix,dim,by omega,?_⟩
  have nz : (orderOf g:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  rw [en,Nat.cast_sub gt.le,sub_div,div_self nz]

/-- A sufficient Leech input indexed in frame shape language.
A single first sector suffices even if the other powers of the
construction in the literature use a different presentation. -/
def FrameIdentifications : Prop :=
  ∀ g ∈ leechReps, 3 ≤ orderOf g → FrameCondition g →
    ∃ h : Aut leechVOA, SameLatticeTurn (action g) (action h) ∧
      ∃ s : Sample h (orderOf h), usesFirst s.twist (pack VnatVOA)

theorem neighbors_of_frames (l : FrameIdentifications) (m : MoonIdentifications) :
    FurtherNeighbors := by
  refine remaining_iff.mpr ⟨fun g mem p _ => (one_reading_iff g).mp ?_,m⟩
  intro Y hy q e cy
  obtain ⟨h,t,s,use⟩ := l g mem p (frame_condition ⟨Y,hy,q,e,cy⟩)
  have a := lift_turn (leechReps_free mem) (by omega) t
  obtain ⟨e',cy'⟩ := a.construction.mp ⟨e,cy⟩
  rw [a.order] at cy'
  exact unique_for_first s.twist hy moon_good (choose_twist q cy' s) use

theorem full_of_frames {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications) (m : MoonIdentifications) : Goal G :=
  full_of_neighbors iso (neighbors_of_frames l m)

#print axioms frame_condition
#print FrameCondition
#print axioms neighbors_of_frames
#print axioms full_of_frames
#check full_of_frames
end MonsterRoute.Canonical.Quartic
