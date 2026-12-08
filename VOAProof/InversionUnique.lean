import GroundLift
import GroundTransfer
import InversionRecognition

/-! Rigidity at the sharp orders. Every successful pair of moves whose
second order is two ends at the concrete Moonshine VOA, up to conformal
isomorphism. No assumption on unknown twisted modules remains. -/
namespace MonsterRoute.Twist
open VOA VOA.Moonshine VOA.Moonshine.LatticeTwisted Canonical

theorem inversion_unique : DoubleCover.InversionUnique := by
  intro M _ _ T simple weights
  obtain ⟨a,_,occupied,all⟩ := weights
  have low : Bottom T ((a:ℂ)/2) := by
    intro v hv
    obtain ⟨d,rfl⟩ := all v hv
    simp
    positivity
  obtain ⟨F,hF⟩ := transfer T low
  obtain ⟨f,hf⟩ := lift_ground leechTwistedModule T theta_sq irreducible simple occupied F hF
  have inv (u k x) : f.symm (T.YM u k x) = leechTwistedModule.YM u k (f.symm x) := by
    apply f.injective
    rw [f.apply_symm_apply,hf,f.apply_symm_apply]
  exact ⟨f.symm,inv,weight_map _ _ f.symm inv⟩

end MonsterRoute.Twist

namespace MonsterRoute.Canonical
open VOA VOA.Moonshine VOA.Moonshine.AutMonster

theorem inversion_unique_neighbor {y} (s : Edge leechPoint 2 y)
    (q : Quiet y) : y = moonPoint :=
  DoubleCover.inversion_neighbor Twist.inversion_unique s q

theorem optimal_destination {a x y}
    (s : Edge (startAt 3) a x) (t : Edge x 2 y) (fin : FinSym y) :
    30 ≤ a ∧ x = leechPoint ∧ y = moonPoint :=
  ⟨(optimal_pair s t fin).2.1,middle_leech s t fin,
    DoubleCover.shortest_endpoint Twist.inversion_unique s t fin⟩

theorem optimal_group {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    {a x y} (s : Edge (startAt 3) a x) (t : Edge x 2 y) (fin : FinSym y) :
    HasGroup y G := by
  rw [(optimal_destination s t fin).2.2]
  exact group_iff.mpr iso

/-- At the componentwise least orders there is exactly one finite
destination in the full graph. -/
theorem sharp_destination (y : Point) :
    Path (startAt 3) [30,2] y ∧ FinSym y ↔ y = moonPoint := by
  constructor
  · rintro ⟨p,fin⟩
    cases p with
    | cons s p =>
      cases p with
      | cons t p =>
        cases p with
        | nil => exact (optimal_destination s t fin).2.2
  · rintro rfl
    exact ⟨sharp_route.1,moon_finite⟩

/-- The outstanding local recognition questions for unrestricted walks.
The order-two Leech neighbor has been discharged. -/
structure FurtherNeighbors : Prop where
  leech : ∀ {n y}, 3 ≤ n → Edge leechPoint n y → Quiet y → y = moonPoint
  moon : ∀ {n y}, Edge moonPoint n y → Quiet y → y = moonPoint

theorem FurtherNeighbors.recognize (h : FurtherNeighbors) : QuietIdentifications where
  leech := by
    intro n Y hy e q
    apply (moon_recognition hy).mp
    by_cases t : n = 2
    · subst n
      exact inversion_unique_neighbor e (quiet_iff.mpr q)
    · exact h.leech (by have := e.order; omega) e (quiet_iff.mpr q)
  moon := by
    intro n Y hy e q
    exact (moon_recognition hy).mp (h.moon e (quiet_iff.mpr q))

theorem full_of_neighbors {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : FurtherNeighbors) : Goal G :=
  route_of_identifications iso h.recognize

#print axioms sharp_destination
#check sharp_destination
#print axioms full_of_neighbors
#check full_of_neighbors
#print axioms Twist.inversion_unique
#print axioms inversion_unique_neighbor
#print axioms optimal_destination
#check optimal_destination
#print axioms optimal_group
end MonsterRoute.Canonical
