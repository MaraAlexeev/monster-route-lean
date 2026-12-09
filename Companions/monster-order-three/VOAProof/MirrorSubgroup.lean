import MirrorBoxExchange

/-! Restriction preserves both comparisons literally. The target
cocycle here has the same formulas as Boxes.restrictPhase. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels Gluing
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G] {L : G → LWModule U} (S : AddSubgroup G)

def restrictTable (D : OrdinaryArrows L) : OrdinaryArrows (fun i : S => L i.val) where
  unit := D.unit
  act := D.act
  op i j k e := D.op i.val j.val k.val (congrArg Subtype.val e)
  live _ _ _ _ := D.live _ _ _ _
  left i := D.left i.val
  create i := D.create i.val

def restrictPhase (Z : Cocycle G Phase) : Cocycle S Phase where
  F x y z := Z.F x.val y.val z.val
  O x y := Z.O x.val y.val
  first x y := Z.first x.val y.val
  middle x y := Z.middle x.val y.val
  last x y := Z.last x.val y.val
  unit x := Z.unit x.val
  pent x y z t := Z.pent x.val y.val z.val t.val
  right x y z := Z.right x.val y.val z.val
  left x y z := Z.left x.val y.val z.val

theorem restrict_tests {D : OrdinaryArrows L} {Z : Cocycle G Phase} (h : PointedTests D Z) :
    PointedTests (restrictTable S D) (restrictPhase S Z) where
  skew _ _ _ _ _ := h.skew _ _ _ _ _
  exterior _ _ _ _ _ _ _ _ _ _ := h.exterior _ _ _ _ _ _ _ _ _ _

#print axioms restrict_tests
end MonsterRoute.Reflection.Single.Series
end
