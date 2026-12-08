import LatticeTurns

/-! A catalogue can be supplied in the coordinates used by its author.
On the Leech side a single construction per algebraic class suffices.
On the Moonshine side all admissible quiet extensions of the chosen
representative must still be identified. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Fractional Lifts Involutions
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem SameTurn.refl {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} (g : Aut V) : SameTurn g g :=
  ⟨1,Nat.coprime_one_left _,1,by simp⟩

/-- The first list consists of actual constructions of Moonshine.
Only the *integral lattice actions* are compared in its coverage test. -/
def Covers (L : Set (Aut leechVOA)) (M : Set (Aut VnatVOA)) : Prop :=
  (∀ h ∈ L, moonPoint ∈ targets h (orderOf h)) ∧
  (∀ g ∈ leechReps, 3 ≤ orderOf g → SpectrumTest g (orderOf g) → realized g →
    ∃ h ∈ L, SameLatticeTurn (action g) (action h)) ∧
  (∀ h ∈ M, Recognized h) ∧
  (∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign → ∃ h ∈ M, SameTurn g h)

theorem Covers.suffices {L M} (c : Covers L M) : FurtherNeighbors := by
  obtain ⟨build,cover,checkMoon,coverMoon⟩ := c
  apply remaining_iff.mpr
  constructor
  · intro g mem p test
    apply (one_reading_iff g).mp
    intro Y hy q e cy
    obtain ⟨h,hh,t⟩ := cover g mem p test ⟨Y,hy,q,e,cy⟩
    have b := build h hh
    rw [class_destination hy q cy t,Set.mem_singleton_iff] at b
    exact b.symm
  intro g p ne
  obtain ⟨h,hh,t⟩ := coverMoon g p ne
  exact t.recognized.mpr (checkMoon h hh)

theorem class_reduction : FurtherNeighbors ↔ ∃ L M, L.Finite ∧ M.Finite ∧ Covers L M := by
  refine ⟨fun f => ?_,fun ⟨_,_,_,_,c⟩ => c.suffices⟩
  obtain ⟨leech,moon⟩ := remaining_iff.mp f
  let L := {g | g ∈ leechReps ∧ 3 ≤ orderOf g ∧ SpectrumTest g (orderOf g) ∧ realized g}
  let M := {g : Aut VnatVOA | 2 ≤ orderOf g ∧ ¬ IsConj g moonSign}
  let _ := ConwayNorton.M8.finite_autVnat
  refine ⟨L,M,leechReps_finite.subset (fun _ h => h.1),Set.toFinite _,?_,?_,
    fun g mem => moon g mem.1 mem.2,fun g p ne => ⟨g,⟨p,ne⟩,SameTurn.refl g⟩⟩
  · rintro g ⟨mem,p,test,r⟩
    exact (one_construction_iff g).mp
      ((one_reading_iff g).mpr (leech g mem p test)) r
  intro g mem p test r
  exact ⟨g,⟨mem,p,test,r⟩,(turn_iff (leechReps_free mem) (by omega)).mpr (SameTurn.refl g)⟩

theorem full_of_classes {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    {L M} (c : Covers L M) : Goal G := full_of_neighbors iso c.suffices

#print axioms Covers.suffices
#print axioms class_reduction
#print axioms full_of_classes
#check class_reduction
#check full_of_classes
end MonsterRoute.Canonical
