import MirrorCoordinates
import OrdinaryArrows

/-! The two scalar identities on a complete ordinary table. The first
uses the skew starting in order i,j. The second uses the associator
from the left-associated tensor product to the right-associated one. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.SkewIntertwiner VOA.Huang.BraidingSkew Channels Gluing
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G] {L : G → LWModule U}

structure PointedTests (D : OrdinaryArrows L) (P : Cocycle G Phase) : Prop where
  skew : ∀ i j t e h,
    skewModes (Lm1 (L t).isMod.toWeakModule) omegaPhase (D.op i j t e).1 =
      scalar (-P.O i j) • (D.op j i t h).1
  exterior : ∀ x y z a b t xy yz az xb,
    Weighted (scalar (P.F x y z)) (D.op x b t xb) (D.op y z b yz)
      (D.op a z t az) (D.op x y a xy)

end MonsterRoute.Reflection.Single.Series
end
