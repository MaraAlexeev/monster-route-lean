import GluedReflection
import GlueTrace

/-! Route theorem from projective fields on the two-circle labels.
The assumptions here do not include existence or regularity of an
auxiliary VOA. They do include the original projective fields. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Fractional Products
open Reflection Involutions Quartic Gluing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {g : Aut V} {N : ℕ}

theorem use_of_same {s t : Sample g N} (eq : Same s t) {Y : Obj}
    (p : usesFirst s.twist Y) : usesFirst t.twist Y := by
  obtain ⟨f,h⟩ := eq
  obtain ⟨z,a,⟨D⟩⟩ := p
  refine ⟨z,a,⟨⟨D.hn,D.period,D.primitive,D.base,f.toLinearMap.comp D.p,?_,?_,?_,?_,?_⟩⟩⟩
  · intro u i x
    simp only [LinearMap.comp_apply,D.intertwine,firstModes,LinearEquiv.coe_coe,h]
  · intro x
    rw [LinearMap.comp_apply,D.eigen,map_smul,LinearMap.comp_apply]
  · intro x hx zero
    exact D.inj x hx (f.injective (zero.trans (map_zero f).symm))
  · obtain ⟨x,hx,ne⟩ := D.live
    exact ⟨x,hx,fun e => ne (f.injective (e.trans (map_zero f).symm))⟩
  · rw [LinearMap.range_comp,D.range,transport_integral s.twist t.twist f h]

def CircleFields (s : Sample g (orderOf g)) : Prop :=
  s.w = 1-1/(orderOf g:ℂ) ∧
  ∃ (_fin : Fintype (glue (orderOf g))) (A : Type) (_add : AddCommGroup A)
    (_mod : @Module ℂ A _ _add.toAddCommMonoid)
    (D : Fields (glue (orderOf g)) A) (C : Conformal D), TraceLaw D.P ∧ Nonempty (Summands C s)

theorem auxiliary_of_fields {s : Sample g (orderOf g)} (bound : 2 ≤ orderOf g)
    (q : V.grading 1 = ⊥) (h : CircleFields s) {Y : Obj}
    (use : usesFirst s.twist Y) : Auxiliary s := by
  obtain ⟨fr,_,_,_,_,_,_,law,⟨T⟩⟩ := h
  exact T.auxiliary (gluePeriods bound) (trace_zero bound law) q (by omega) fr use

/-- It suffices to give projective fields in the Fricke cases and a
Leech placement in the other cases, once for each realized trace vector. -/
def GluingCases (K : ℕ) : Prop :=
  ∀ g : Aut VnatVOA, 2 ≤ orderOf g → ¬ IsConj g moonSign →
    ∀ s : Sample g (orderOf g), ∀ Y : Obj, Good Y →
    (∃ e : ExtendsFixed g Y.V, Cyclic (orderOf g) e) → usesFirst s.twist Y →
    ∃ t : Sample g (orderOf g),
      readings g (K := K) s = readings g t ∧ (fits t leechVOA ∨ CircleFields t)

theorem references_of_fields {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → VnatVOA.grading d ≤ O₂ VnatVOA)
    (h : GluingCases K) : ReferenceCases K := by
  intro g bound off s Y hy e use
  obtain ⟨t,eq,p⟩ := h g bound off s Y hy e use
  have st := same_tests (by omega : 0 < orderOf g) (pow_orderOf_eq_one g) cut s t eq
  exact ⟨t,eq,p.imp id (fun a => auxiliary_of_fields bound VnatVOA_grading_one a
    (use_of_same st use))⟩

theorem full_of_fields {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (l : FrameIdentifications)
    (m : ∀ K : ℕ, (∀ d : ℤ, (K:ℤ) ≤ d → VnatVOA.grading d ≤ O₂ VnatVOA) →
      GluingCases K) : Goal G :=
  full_of_references iso l (fun _ cut => references_of_fields cut (m _ cut))

#print axioms use_of_same
#print axioms auxiliary_of_fields
#print axioms references_of_fields
#print axioms full_of_fields
#check full_of_fields
end MonsterRoute.Canonical
