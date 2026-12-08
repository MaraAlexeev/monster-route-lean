import StaticExact
import OperatorRoute

/-! The static circle test characterizes regularity and holomorphicity
in the reconstructed comparison. This is independent of the reverse
passage. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic.Placement
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A F : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    {D : Seeds.Cycle U t vac T (2*n)} {C : Seeds.Stress (insert t U) vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}
    (B : Placement g h D C) {R : Static.Data A F} {j : F → A}
    (H : R.Realized B.z j)

include H in
theorem static_test (sd : (D.algebra C).SelfDual) (test : R.Test) : B.Test := by
  obtain ⟨Q,inv,rad,unit⟩ := DoubleCover.normalized_of_self D.live sd
  intro d p x m
  exact H.sound inv rad (NeZero.pos (2*n)) ((D.line C B.stress).period (root n))
    unit test d p _ (B.j.grade _ m) ((B.copy.range _).mpr ⟨x,rfl⟩)

include H in
theorem static_iff (fix : ∀ w, B.z (j w) = j w) (sf : StronglyFinite (D.algebra C)) :
    R.Test ↔ Good (pack (D.algebra C)) := by
  constructor
  · intro test
    exact ⟨D.live,(B.neutral_test (B.static_test H sf.selfDual test)).regular sf⟩
  intro good
  obtain ⟨Q,inv,_,unit⟩ := DoubleCover.normalized_of_self D.live sf.selfDual
  have all := (ZhuTest.dimension_iff (V := D.algebra C) D.live).mp
    (Heat.holomorphic_dimension (D.algebra C) good.2.1 good.2.2)
  exact H.complete inv fix (D.line C B.stress) (root n) B.project_grade rfl unit
    (fun d p _ m _ => all d p m)

include H in
theorem compare_static (test : R.Test) (back : B.Back)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint :=
  B.compare (B.static_test H (B.prepare hy cy quiet odd comm oh neg).1.selfDual test)
    back hy cy quiet odd comm oh neg

#print axioms static_iff
#print axioms compare_static
end MonsterRoute.Canonical.Quartic.Placement
