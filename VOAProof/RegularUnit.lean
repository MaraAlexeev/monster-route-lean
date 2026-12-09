import FixedRestriction
import VOA.Classification.COne.LatticeNice

/-! Concrete inputs for cyclic regularity. The identity element in
the fixed-input lifting lemma asks for rationality on its literal
fixed subalgebra. A nonzero evaluation into the unit is onto. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA Products Canonical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 6144
variable {A B M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}

theorem rational_pull (j : Inclusion W V) (onto : Function.Surjective j.f)
    (rat : AdmissiblyRational V) : AdmissiblyRational W :=
  VOA.Classification.COne.admissiblyRational_of_iso
    (LinearEquiv.ofBijective j.f ⟨j.inj,onto⟩) j.hom j.conformal rat

theorem identity_rational (rat : AdmissiblyRational V) :
    AdmissiblyRational (fixedTheory (1 : Aut V)) := by
  let J := Reflection.original (1 : Aut V)
  intro X _ _ N
  exact rational_pull J.j (fun x => (J.range x).mp rfl) rat N

theorem rational_copy {g : Aut V} (I : FixedCopy W g)
    (rat : AdmissiblyRational (fixedTheory g)) : AdmissiblyRational W := by
  let J := Reflection.original g
  have inside (x) : I.j.f x ∈ LinearMap.range J.j.f := (J.range _).mp (I.fx x)
  intro X _ _ N
  refine rational_pull (J.j.factor I.j inside) ?_ rat N
  intro y
  obtain ⟨x,h⟩ := (I.range _).mp (J.fx y)
  exact ⟨x,J.j.inj ((J.j.factor_apply _ inside x).trans h)⟩

theorem onto_unit (simple : V.IsSimple) {N : WeakModule V M}
    (f : N.Hom (adjointModule V).toWeakModule) (nz : f.toLinearMap ≠ 0) :
    Function.Surjective f.toLinearMap := by
  have ideal : ∀ u x k, x ∈ LinearMap.range f.toLinearMap →
      V.smul u k x ∈ LinearMap.range f.toLinearMap := by
    rintro u _ k ⟨x,rfl⟩
    exact ⟨_,f.map_act u k x⟩
  rcases simple.2 _ ideal with h|h
  · exact (nz (LinearMap.range_eq_bot.mp h)).elim
  · exact LinearMap.range_eq_top.mp h

#print axioms identity_rational
#print axioms rational_copy
#print axioms onto_unit
end MonsterRoute.CyclicFinite
