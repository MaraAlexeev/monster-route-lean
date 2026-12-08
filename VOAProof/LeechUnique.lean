import GolayUnique

/-! Recognition of the Leech lattice from its shortest vectors.
No unimodularity, coordinate frame or prescribed code is assumed. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine Neighbour

theorem leech_shell (L : VOA.IntegralLattice.{0}) (h : Frame.Geometry L) : ShellMatch L :=
  Kissing.geometry_of_code Kissing.golay_unique h

/-- Every even positive integral lattice of rank 24 with minimum at
least four and 196560 norm-four vectors is the concrete Leech lattice. -/
theorem leech_unique (L : VOA.IntegralLattice.{0}) (h : Frame.Geometry L) :
    ∃ e : leech.carrier ≃ₗ[ℤ] L.carrier,
      ∀ x y, L.form (e x) (e y) = leech.form x y := by
  obtain ⟨f,t⟩ := leech_shell L h
  obtain ⟨e,u,_⟩ := extend_shell L h.2.2.1 h.1 f t
  exact ⟨e,u⟩

/-- In particular the two sets of shortest vectors correspond bijectively
with every inner product preserved. -/
theorem kissing_unique (L : VOA.IntegralLattice.{0}) (h : Frame.Geometry L) :
    ∃ f : Minimal leech ≃ Minimal L,
      ∀ x y, L.form (f x).val (f y).val = leech.form x.val y.val := by
  obtain ⟨e,t⟩ := leech_unique L h
  let f : Minimal leech ≃ Minimal L :=
    { toFun := fun x => ⟨e x.val,(t _ _).trans x.property⟩
      invFun := fun y => ⟨e.symm y.val,by rw [← t,e.apply_symm_apply,y.property]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact ⟨f,fun x y => t x.val y.val⟩

theorem Frame.leech_isometry {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} (F : Frame V)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24) :
    ∃ e : leech.carrier ≃ₗ[ℤ] (F.lattice sr hol c).carrier,
      ∀ x y, (F.lattice sr hol c).form (e x) (e y) = leech.form x y :=
  leech_unique _ (F.lattice_geometry sr hol c)

#print axioms leech_shell
#print axioms leech_unique
#print axioms kissing_unique
#print axioms Frame.leech_isometry
#check leech_unique
#check kissing_unique
#check Frame.leech_isometry
end MonsterRoute.Canonical
