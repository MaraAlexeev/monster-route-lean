import MixedAdmissible
import ReverseRoute
import FrameCondition

/-! Isolate the standard cyclic orbifold theorem from the recognition
problem. Its forward construction and just the middle sector of inversion
suffice. The mixed turn meets all positivity and type-zero tests, including
for odd composite orders. The standard construction itself is an open
input here, stated without reference to Leech, Moonshine or uniqueness. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

/-- A restricted form of cyclic orbifold existence and inversion. The source and
order are parameters. The only required reverse datum for
an even order is the middle sector over the original neutral algebra. -/
def CyclicConstructionAt (X : Obj) (N : ℕ) : Prop :=
  ∀ (t : Aut X.V), AdmissibleTurn X t N →
      ∃ (Z : Obj) (_hz : Good Z) (j : ExtendsFixed t Z.V) (z : Aut Z.V) (a : ℂ),
        Labelled (X := X) (Z := Z) j N z a ∧
        ∀ n : ℕ, 2*n = N →
          ∃ (k : ExtendsFixed z X.V) (b : ℂ), IsPrimitiveRoot b N ∧
            Sector N n k t (b^n) ∧
            ∀ (u : (orbifold (Subgroup.zpowers t)).carrier)
              (v : (orbifold (Subgroup.zpowers z)).carrier), j.f u = v.val → k.f v = u.val

def CyclicConstruction : Prop := ∀ N, CyclicConstructionAt (pack leechVOA) N

namespace Quartic
open Lifts
variable {g : Aut leechVOA}

theorem odd_recognized_at (construct : CyclicConstructionAt (pack leechVOA) (2*orderOf g)) (odd : Odd (orderOf g)) :
    Recognized g := by
  intro Y hy quiet e cy
  obtain ⟨h,c,oh,inv⟩ := commuting_inversion (free_of_quiet e quiet)
  obtain ⟨i,_⟩ := inversion_move oh inv
  have sq : h*h = 1 := by rw [← pow_two,← oh,pow_orderOf_eq_one]
  have ok := mixed_admissible cy quiet odd c oh
    (fun _ hx => order_two_negates i VnatVOA_grading_one sq hx)
  obtain ⟨Z,hz,j,z,a,L,back⟩ := construct _ ok
  exact odd_recognizes hy cy quiet odd c oh inv (Or.inl ⟨Z,hz,j,z,a,L,back _ rfl⟩)

theorem odd_recognized (construct : CyclicConstruction) (odd : Odd (orderOf g)) : Recognized g :=
  odd_recognized_at (construct _) odd

theorem three_recognized (construct : CyclicConstructionAt (pack leechVOA) 6)
    (ord : orderOf g = 3) : Recognized g :=
  odd_recognized_at (by rw [ord]; exact construct) (by rw [ord]; exact ⟨1,rfl⟩)

theorem odd_orbifold_at_two (construct : CyclicConstruction) (odd : Odd (orderOf g))
    (live : realized g) (s : Sample g (orderOf g)) : atTwo s :=
  (at_two_iff live s).mp (odd_recognized construct odd)

/-- Only even orders survive on the Leech side once the general cyclic
construction is available. Realized odd turns require no frame input. -/
theorem neighbors_of_even_frames (construct : CyclicConstruction)
    (even_frames : ∀ g ∈ leechReps, 3 ≤ orderOf g → Even (orderOf g) → FrameCondition g →
      ∃ h : Aut leechVOA, SameLatticeTurn (action g) (action h) ∧
        ∃ s : Sample h (orderOf h), usesFirst s.twist (pack VnatVOA))
    (m : MoonIdentifications) : FurtherNeighbors := by
  refine remaining_iff.mpr ⟨fun g mem p _ => (one_reading_iff g).mp ?_,m⟩
  rcases Nat.even_or_odd (orderOf g) with even | odd
  · intro Y hy q e cy
    obtain ⟨h,t,s,use⟩ := even_frames g mem p even (frame_condition ⟨Y,hy,q,e,cy⟩)
    have a := lift_turn (leechReps_free mem) (by omega) t
    obtain ⟨e',cy'⟩ := a.construction.mp ⟨e,cy⟩
    rw [a.order] at cy'
    exact unique_for_first s.twist hy moon_good (choose_twist q cy' s) use
  exact odd_recognized construct odd

#print axioms odd_recognized_at
#print axioms three_recognized
#print axioms odd_recognized
#print axioms odd_orbifold_at_two
#print axioms neighbors_of_even_frames
end Quartic
end MonsterRoute.Canonical
