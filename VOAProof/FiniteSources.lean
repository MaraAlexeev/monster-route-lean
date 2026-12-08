import LeechLifts
import MoveCoordinates
import InversionUnique

/-! A finite set of source symmetries suffices for local recognition.
The quantifier over extensions of a fixed symmetry is still genuine.
No classification of the targets is assumed in the reduction. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

def leechReps := Lifts.representatives.choose

theorem leechReps_finite : leechReps.Finite := Lifts.representatives.choose_spec.1

theorem leechReps_free {g} (h : g ∈ leechReps) : Lifts.Free g :=
  Lifts.representatives.choose_spec.2.1 g h

/-- Keep the entire cyclic construction when choosing a lift. -/
theorem concrete_leech {n y} (s : Edge leechPoint n y) (q : Quiet y) :
    ∃ k ∈ leechReps, orderOf (Lifts.action k) = n ∧
      ∃ Y, Good Y ∧ point Y = y ∧ ∃ e : ExtendsFixed k Y.V, Cyclic n e := by
  obtain ⟨Y,hy,eq,g,e,cy⟩ := concrete_source (X := pack leechVOA) s
  obtain ⟨k,hk,o,u,t⟩ := Lifts.representatives.choose_spec.2.2 g
    (Lifts.free_of_quiet e (quiet_iff.mp (eq.symm ▸ q)))
  have p := o.symm.trans cy.2.1
  let j : Inclusion leechVOA leechVOA :=
    ⟨u.toLinearEquiv.toLinearMap,u.toLinearEquiv.injective,⟨u.map_vacuum,u.map_smul'⟩,u.map_omega⟩
  exact ⟨k,hk,p,Y,hy,eq,move_forward j u.toLinearEquiv.bijective t
    ((Lifts.exact_order (leechReps_free hk)).trans p) cy⟩

/-- The source and symmetry are fixed. Only the target and its construction vary. -/
def Recognized {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    (g : Aut V) : Prop :=
  ∀ Y : Obj, Good Y → Y.quiet → ∀ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e → point Y = moonPoint

abbrev SourceCases :=
  {k : Aut leechVOA // k ∈ leechReps ∧ 3 ≤ orderOf k} ⊕
  {k : Aut VnatVOA // 2 ≤ orderOf k}

instance : Finite SourceCases := by
  let _ : Finite {k : Aut leechVOA // k ∈ leechReps ∧ 3 ≤ orderOf k} :=
    (leechReps_finite.subset (fun _ h => h.1)).to_subtype
  let _ := ConwayNorton.M8.finite_autVnat
  unfold SourceCases
  infer_instance

def test : SourceCases → Prop
  | .inl k => Recognized k.val
  | .inr k => Recognized k.val

theorem finite_reduction : FurtherNeighbors ↔ ∀ i, test i := by
  constructor
  · intro h i
    cases i with
    | inl k =>
      intro Y hy q e cy
      exact h.leech k.property.2 ⟨_,_,leech_good,hy,rfl,rfl,k.val,e,cy⟩ (quiet_iff.mpr q)
    | inr k =>
      intro Y hy q e cy
      exact h.moon ⟨_,_,moon_good,hy,rfl,rfl,k.val,e,cy⟩ (quiet_iff.mpr q)
  intro h
  constructor
  · intro n y bound s q
    obtain ⟨k,hk,ho,Y,hy,rfl,e,cy⟩ := concrete_leech s q
    clear ho
    have ord := cy.2.1
    subst n
    exact (show Recognized k from h (.inl ⟨k,hk,bound⟩)) Y hy (quiet_iff.mp q) e cy
  · intro n y s q
    obtain ⟨Y,hy,rfl,k,e,cy⟩ := concrete_source (X := pack VnatVOA) s
    have ord := cy.2.1
    subst n
    exact (show Recognized k from h (.inr ⟨k,cy.1⟩)) Y hy (quiet_iff.mp q) e cy

theorem finite_orders :
    {n | ∃ y, Quiet y ∧ (Edge leechPoint n y ∨ Edge moonPoint n y)}.Finite := by
  let _ := ConwayNorton.M8.finite_autVnat
  apply ((leechReps_finite.image (fun k => orderOf (Lifts.action k))).union
    (Set.finite_range (fun k : Aut VnatVOA => orderOf k))).subset
  rintro n ⟨y,q,s|s⟩
  · obtain ⟨k,hk,o,_⟩ := concrete_leech s q
    exact Or.inl ⟨k,hk,o⟩
  · obtain ⟨_,_,_,k,_,cy⟩ := concrete_source (X := pack VnatVOA) s
    exact Or.inr ⟨k,cy.2.1⟩

theorem full_of_cases {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (h : ∀ i, test i) : Goal G := full_of_neighbors iso (finite_reduction.mpr h)

#print axioms concrete_leech
#print axioms finite_reduction
#check finite_reduction
#print axioms finite_orders
#check finite_orders
#print axioms full_of_cases
#check full_of_cases
end MonsterRoute.Canonical
