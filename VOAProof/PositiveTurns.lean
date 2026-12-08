import StrictEnergy

/-! A sufficient input on the Leech side in the form of a single
primitive sector per positive, anomaly-free algebraic class. Positivity
and integrality are computed from the source. Neither is imposed as
an extra condition on the definition of a move. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Fractional Lifts Involutions
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The shift above one is positive and is integral in units of
1/order. Balance uses all 24 eigenangles with multiplicity. -/
def PositiveTurn (g : Aut leechVOA) : Prop :=
  Free g ∧ ∃ (F : Frame leechVOA) (r : Axis → ℕ) (a : ℕ),
    (∀ i, 0 < r i ∧ r i < orderOf g ∧
      (F.b i).val ∈ g.twistedEigenspace (orderOf g) (r i)) ∧
    Balance (orderOf g) a r ∧ orderOf g < a

theorem positive_of_realized {g : Aut leechVOA} (h : realized g) : PositiveTurn g := by
  obtain ⟨Y,_,q,e,cy⟩ := h
  obtain ⟨F,r,a,ph,_,b,_⟩ := leech_spectrum cy q
  exact ⟨free_of_quiet e q,F,r,a,ph,b,Quartic.above_one cy q F r ph b⟩

/-- Only the first sector in Moonshine is requested. Its lift, generator,
lattice coordinates and model of the twisted module may all be chosen
for convenience. No construction of the other powers is required. -/
def PositiveIdentifications : Prop :=
  ∀ g ∈ leechReps, 3 ≤ orderOf g → PositiveTurn g →
    ∃ h : Aut leechVOA, SameLatticeTurn (action g) (action h) ∧
      ∃ s : Sample h (orderOf h), usesFirst s.twist (pack VnatVOA)

theorem leech_of_positive (id : PositiveIdentifications) (g : Aut leechVOA)
    (mem : g ∈ leechReps) (bound : 3 ≤ orderOf g) : Recognized g := by
  intro Y hy q e cy
  have pos := positive_of_realized (g := g) ⟨Y,hy,q,e,cy⟩
  obtain ⟨h,t,s,use⟩ := id g mem bound pos
  have a := lift_turn pos.1 (by omega) t
  obtain ⟨e',cy'⟩ := a.construction.mp ⟨e,cy⟩
  have o := a.order
  rw [o] at cy'
  exact unique_for_first s.twist hy moon_good (choose_twist q cy' s) use

def MoonIdentifications : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → Recognized g

theorem neighbors_of_positive (l : PositiveIdentifications) (m : MoonIdentifications) :
    FurtherNeighbors := by
  refine remaining_iff.mpr ⟨fun g mem p _ => ?_,m⟩
  exact (one_reading_iff g).mp (leech_of_positive l g mem p)

theorem full_of_positive {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : PositiveIdentifications) (m : MoonIdentifications) : Goal G :=
  full_of_neighbors iso (neighbors_of_positive l m)

#print axioms positive_of_realized
#check positive_of_realized
#print axioms leech_of_positive
#print axioms neighbors_of_positive
#print axioms full_of_positive
#check full_of_positive
end MonsterRoute.Canonical
