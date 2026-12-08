import MiddleColumn
import OrderedColumn

/-! One order of association on just the middle column suffices
once the forward mixed move has been constructed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional PowerSectors.Desc
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Obj} {n : ℕ}

variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

/-- A forward move for the product turn supplies all the data
for one explicit system of identities. Verifying it would identify
the given quiet successor with Moonshine. -/
theorem ordered_middle (hy : Good Y) (hz : Good Z) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (forward : Cyclic (2*n) j) :
    ∃ T : ReturnGrid j (2*n), PositiveRows T ∧
      Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a ∧
      ((T.atPower n).Ordered → point Y = moonPoint) := by
  obtain ⟨T,pos,lab,h⟩ := middle_recognizes hy hz cy quiet odd comm oh neg forward
  exact ⟨T,pos,lab,fun one => h ((T.atPower n).ordered_iff.mp one)⟩

#print axioms ordered_middle
end MonsterRoute.Canonical.Quartic
end
