import MiddleColumn
import MovingColumn

/-! Ordinary outputs of moving pairs on just the middle column suffice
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
theorem moving_middle (hy : Good Y) (hz : Good Z) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (forward : Cyclic (2*n) j) :
    ∃ T : ReturnGrid j (2*n), PositiveRows T ∧
      Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a ∧
      ((T.atPower n).MovingPairs → point Y = moonPoint) := by
  obtain ⟨T,pos,lab,h⟩ := middle_recognizes hy hz cy quiet odd comm oh neg forward
  exact ⟨T,pos,lab,fun one => h (((T.atPower n).moving_iff leech_good.2.1.simple).mp one)⟩

#print axioms moving_middle
end MonsterRoute.Canonical.Quartic
end
