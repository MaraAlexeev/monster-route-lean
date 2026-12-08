import SignExclusion

/-! Remove the entire conjugacy class of the defining Moonshine
involution from local recognition. Any admissible target in that
class must be the Leech theory. This does not assert existence of
a move in the reverse direction. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Involutions
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem sign_conjugate {g : Aut VnatVOA} (conj : IsConj g moonSign) {Y : Obj}
    {e : ExtendsFixed g Y.V} {n : ℕ} (cy : Cyclic n e) : ¬ Y.quiet := by
  obtain ⟨u,h⟩ := conj
  let v : Aut VnatVOA := u.val
  have eq : v * g = moonSign * v := h
  have ord : n = 2 := cy.2.1.symm.trans ((SemiconjBy.orderOf_eq v eq).trans sign_order)
  subst n
  let j : Inclusion VnatVOA VnatVOA :=
    ⟨v.toLinearEquiv.toLinearMap,v.toLinearEquiv.injective,⟨v.map_vacuum,v.map_smul'⟩,v.map_omega⟩
  obtain ⟨_,t⟩ := move_forward (g := g) (k := moonSign) j v.toLinearEquiv.bijective
    (fun x => congrArg (fun a : Aut VnatVOA => a x) eq) sign_order cy
  exact sign_restores t

theorem sign_destination {g : Aut VnatVOA} (conj : IsConj g moonSign) {Y : Obj}
    (hy : Good Y) {e : ExtendsFixed g Y.V} {n : ℕ} (cy : Cyclic n e) :
    point Y = leechPoint := by
  have step : Edge moonPoint n (point Y) := ⟨_,_,moon_good,hy,rfl,rfl,g,e,cy⟩
  have c := step.stays (second_edge.stays (first_edge.stays initial24))
  rcases classify_currents Y hy (c Y rfl hy.1) with ss|l|q
  · exact (quiet_blocks_ss step.order step.both.2 quiet_moon ss).elim
  · exact same.mpr l
  exact (sign_conjugate conj cy q).elim

def RemainingCases : Prop :=
  (∀ g : Aut leechVOA, g ∈ leechReps → 3 ≤ orderOf g → SpectrumTest g (orderOf g) →
    realized g → oneReading g) ∧
  (∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → Recognized g)

theorem remaining_iff : FurtherNeighbors ↔ RemainingCases := by
  rw [spectrum_reduction]
  apply and_congr (forall_congr' fun g => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => one_reading_iff g)
  constructor
  · exact fun h g p _ => h g p
  intro h g p
  by_cases t : IsConj g moonSign
  · exact fun _ _ q _ cy => (sign_conjugate t cy q).elim
  exact h g p t

theorem full_of_remaining {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : RemainingCases) : Goal G := full_of_neighbors iso (remaining_iff.mpr h)

#print axioms sign_conjugate
#print axioms sign_destination
#check sign_destination
#print axioms remaining_iff
#print axioms full_of_remaining
#check full_of_remaining
end MonsterRoute.Canonical
