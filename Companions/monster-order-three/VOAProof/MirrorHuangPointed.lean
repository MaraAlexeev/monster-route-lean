import MirrorHuangUnit
import MirrorPointedTests
import PointedCocycle

/-! Convert the library's ordinary braided tensor structure into
concrete comparisons on any normalized pointed family. The heavy
upstream coherence package is isolated in Data. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang VOA.Huang.FusionProduct VOA.Huang.TensorCat CategoryTheory
open MonsterRoute.Channels MonsterRoute.Gluing
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 23000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

structure Core (F : FusionChoice U) where
  B : AssociatorFamily F
  evaluates : Evaluates F B
  nat : ∀ {X Y Z X' Y' Z' : Ordinary U} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    tensorHom F (tensorHom F f g) h ≫ (B X' Y' Z').hom =
      (B X Y Z).hom ≫ tensorHom F f (tensorHom F g h)
  pent : PentagonOnModes F B
  tri : TriangleOnModes F B

variable {F : FusionChoice U}
abbrev Core.tensor (c : Core F) :=
  monoidalCategoryOfModes F c.B c.nat c.pent c.tri

theorem Core.additive (c : Core F) :
    @MonoidalPreadditive (Ordinary U) _ _ c.tensor := by
  let _ := c.tensor
  refine { whiskerLeft_zero := ?_, zero_whiskerRight := ?_,
           whiskerLeft_add := fun f g => tensorHom_add_right F _ f g,
           add_whiskerRight := fun f g => tensorHom_add_left F f g _ }
  · intro X Y Z
    have h := tensorHom_smul_right F (0:ℂ) (𝟙 X) (0 : Y ⟶ Z)
    rw [zero_smul,zero_smul] at h
    exact h
  intro X Y Z
  have h := tensorHom_smul_left F (0:ℂ) (0 : Y ⟶ Z) (𝟙 X)
  rw [zero_smul,zero_smul] at h
  exact h

theorem Core.linear (c : Core F) :
    letI := c.tensor
    letI := c.additive
    MonoidalLinear ℂ (Ordinary U) :=
  letI := c.tensor
  letI := c.additive
  { whiskerLeft_smul := fun _ _ _ a f => tensorHom_smul_right F a _ f
    smul_whiskerRight := fun a _ _ f _ => tensorHom_smul_left F a f _ }

structure Data (F : FusionChoice U) where
  c : Core F
  braided : @BraidedCategory (Ordinary U) _ c.tensor
  upper : ∀ X Y : Ordinary U, @BraidedCategory.braiding (Ordinary U) _ c.tensor braided X Y =
    BraidRibbon.braiding F X Y

variable {G : Type} [AddCommGroup G] {L : G → LWModule U}

theorem pointed (d : Data F) (su : StronglyRational U) (D : OrdinaryArrows L)
    (simple : ∀ i, (L i).IsIrreducibleLW)
    (forced : ∀ i j, Forced (L i) (L j) (L (i+j)))
    (line : ∀ i j, Spans (D.op i j (i+j) rfl)) :
    ∃ P, PointedTests D P := by
  let _ := d.c.tensor
  let _ := d.c.additive
  let _ := d.c.linear
  let _ := d.braided
  have live (i j t : G) (e : i+j=t) : IsUniversal (D.op i j t e) := by
    subst t
    exact universal _ (D.live _ _ _ _) (simple _) (forced i j) (line i j) su
  let X := fun i => obj (L i)
  let m : Pointed.Product X := fun i j t e => arrow F _ (live i j t e)
  obtain ⟨P,a,b⟩ := Pointed.cocycle X m (neutral D)
    (fun i => identity_live _) (fun i => scalar_end (simple i))
    (fun i => left_unit D F i (simple i) (live _ _ _ _))
    (fun i => right_unit D F i (simple i) (live _ _ _ _))
  refine ⟨P,?_,?_⟩
  · intro i j t e h
    have q := b i j t e h
    rw [d.upper] at q
    exact actual_skew F _ _ (live i j t e) (live j i t h) _ q
  intro x y z i j t xy yz iz xj
  exact actual_association F d.c.B d.c.evaluates _ _ _ _
    (live x j t xj) (live y z j yz) (live i z t iz) (live x y i xy) _ (a x y z i j t xy yz iz xj)

#print axioms pointed
end MonsterRoute.Reflection.Single.Series.Native
end
