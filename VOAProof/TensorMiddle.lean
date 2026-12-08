import ColumnAxes
import LeechWindow

/-! The odd middle comparison from the two original ordinary algebras.
A forward mixed move is still required. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional PowerSectors.Desc OppositeTensor
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Obj} {n : ℕ} [NeZero n]
variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

def OrdinaryAxes (T : ReturnGrid j (2*n)) : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C) (_b : BraidedCategory C)
    (_a : Abelian C) (R : Realization (fixedTheory (g*h)) C)
    (P Q : Phases C (Fin (2*n))) (p : P.Onto) (q : Q.Onto)
    (F : Phases.Axis P p R leechVOA) (L : Phases.Axis Q q R Z.V),
    R.Full ∧ R.Simples ∧ ReturnGrid.SourceAxis F ∧ T.OldAxis L

theorem tensor_middle (hy : Good Y) (hz : Good Z) (cy : Cyclic n e)
    (quiet : Y.quiet) (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) (forward : Cyclic (2*n) j) :
    ∃ T : ReturnGrid j (2*n), PositiveRows T ∧
      Labelled (X := pack leechVOA) (Z := Z) j (2*n) T.z T.a ∧
      (OrdinaryAxes T → point Y = moonPoint) := by
  obtain ⟨T,pos,lab,k⟩ := moving_middle hy hz cy quiet odd comm oh neg forward
  refine ⟨T,pos,lab,?_⟩
  rintro ⟨C,_,_,_,_,R,P,Q,p,q,F,L,f,r,H,O⟩
  exact k ((T.atPower n).moving_of_axes leech_good.2.1.simple H O f r (old_strong T.per).c2Cofinite)

#print axioms tensor_middle
end MonsterRoute.Canonical.Quartic
