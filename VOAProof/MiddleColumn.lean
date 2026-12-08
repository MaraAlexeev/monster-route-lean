import ReverseColumns
import ReverseRoute

/-! Only the explicit middle column is needed on the reverse side
of the odd Leech comparison. Retain the specified dual generator. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional PowerSectors.Desc
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Obj} {n : ℕ}

theorem middle_return {g h : Aut X.V} {j : ExtendsFixed (g*h) Z.V}
    (hx : Good X) (cy : Cyclic (2*n) j)
    (T : ReturnGrid j (2*n)) (positive : PositiveRows T)
    (joint : (T.atPower n).JointJacobi) :
    Returns (X := X) (Z := Z) (g := g) (h := h) j T.z n := by
  have hn := cy.1
  refine ⟨T.back,T.a,T.pr,(T.atPower n).reverse_sector hx.2.1.simple cy.2.1 hn positive
    (show 0 < n by omega) (show n < 2*n by omega) joint,?_⟩
  intro u v eq
  exact congrArg Subtype.val (show T.inverseCopy.f v = u from
    j.inj ((T.back_apply v).trans eq.symm))

variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

/-- A forward move for the product turn supplies all the data
for one explicit system of identities. Verifying it would identify
the given quiet successor with Moonshine. -/
theorem middle_recognizes (hy : Good Y) (hz : Good Z) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (forward : Cyclic (2*n) j) :
    ∃ T : ReturnGrid j (2*n), PositiveRows T ∧
      Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a ∧
      ((T.atPower n).JointJacobi → point Y = moonPoint) := by
  obtain ⟨z,a,L⟩ := label_edge (X := pack leechVOA) (Z := Z) forward
  obtain ⟨T,positive,ez,ea⟩ := labelled_rows leech_good.2.1 hz.2.1 forward.1 forward.2.1
    L.pr L.ord L.fix L.sec
  have lab : Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a := by
    rw [ez,ea]
    exact L
  exact ⟨T,positive,lab,fun joint => return_recognizes hy hz cy quiet odd comm oh neg lab
    (middle_return (X := pack leechVOA) (Z := Z) (g := g) (h := h)
      leech_good forward T positive joint)⟩

#print axioms middle_return
#print axioms middle_recognizes
end MonsterRoute.Canonical.Quartic
end
