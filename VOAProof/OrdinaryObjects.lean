import AlgebraPieces
import OrdinaryComparison

/-! A uniform ordinary comparison for ungraded modules. The coefficient
map includes logarithmic powers so faithfulness needs no assertion
about absence of logarithms. The comparison at invertibles only uses
the coefficient of logarithmic degree zero. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA
universe v u
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]

structure Ordinary (W : VertexOperatorAlgebra D) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  act : OrdVModule W V

attribute [instance] Ordinary.add Ordinary.mod

namespace Ordinary
variable {X Y Z : Ordinary W}

def vacuum (W : VertexOperatorAlgebra D) : Ordinary W := { V := D, act := adjointModule W }

structure Map (X Y : Ordinary W) where
  f : X.V →ₗ[ℂ] Y.V
  act : Channels.Respects X.act Y.act f

def ident (X : Ordinary W) : Map X X := ⟨LinearMap.id,fun _ _ _ => rfl⟩
def Map.thenMap (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨g.f.comp f.f,fun u k x => (congrArg g.f (f.act u k x)).trans (g.act u k _)⟩

theorem Map.ext {f g : Map X Y} (h : ∀ x, f.f x = g.f x) : f=g := by
  have e := LinearMap.ext h
  cases f
  cases g
  cases e
  rfl

structure Image (W : VertexOperatorAlgebra D) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  obj : Ordinary W → C
  send : ∀ {X Y}, Map X Y → (obj X ⟶ obj Y)
  id : ∀ X, send (ident X) = 𝟙 _
  comp : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z), send (f.thenMap g) = send f ≫ send g
  unit : 𝟙_ C ≅ obj (vacuum W)
  coefficient : ∀ {X Y Z}, (obj X ⊗ obj Y ⟶ obj Z) → ℂ → ℕ → X.V → Y.V → Z.V
  faithful : ∀ {X Y Z} (f g : obj X ⊗ obj Y ⟶ obj Z),
    (∀ n l x y, coefficient f n l x y = coefficient g n l x y) → f=g
  zero : ∀ X Y Z n l x y, coefficient (0 : obj X ⊗ obj Y ⟶ obj Z) n l x y = 0
  inputs : ∀ {X X' Y Y' Z} (a : Map X X') (b : Map Y Y') (f : obj X' ⊗ obj Y' ⟶ obj Z) n l x y,
    coefficient ((send a ⊗ₘ send b) ≫ f) n l x y = coefficient f n l (a.f x) (b.f y)
  output : ∀ {X Y Z Z'} (f : obj X ⊗ obj Y ⟶ obj Z) (h : Map Z Z') n l x y,
    coefficient (f ≫ send h) n l x y = h.f (coefficient f n l x y)
  exactness : ∀ {X : C} (f : X ⟶ 𝟙_ C), Epi f → ∀ Y, Epi (Y ◁ f)

namespace Image
variable (F : Image W C)

def iso (f : Map X Y) (g : Map Y X)
    (left : Function.LeftInverse g.f f.f) (right : Function.RightInverse g.f f.f) :
    F.obj X ≅ F.obj Y where
  hom := F.send f
  inv := F.send g
  hom_inv_id := by rw [← F.comp,show f.thenMap g = ident X from Map.ext left,F.id]
  inv_hom_id := by rw [← F.comp,show g.thenMap f = ident Y from Map.ext right,F.id]

structure Models {R : Realization W C} {S : SimpleScalars C} (K : OrdinaryComparison R S) where
  equiv : ∀ X x, (R.model (F.obj X) x).carrier ≃ₗ[ℂ] X.V
  read : ∀ {X Y Z} (x : HasInverse (F.obj X)) (y : HasInverse (F.obj Y))
    (z : HasInverse (F.obj Z)) (f : F.obj X ⊗ F.obj Y ⟶ F.obj Z) (n : ℤ) u v,
    equiv Z z ((R.read x y z f).val n u v) =
      F.coefficient f n 0 (equiv X x u) (equiv Y y v)
  left : ∀ {X} (x : HasInverse (F.obj X)) (j : Map (vacuum W) X) (q : 𝟙_ C ≅ F.obj X),
    q.hom = F.unit.hom ≫ F.send j → ∀ {Y : C} (y : HasInverse Y) (u : D) (n : ℤ) v,
    (R.read x y y ((q.inv ▷ Y) ≫ (λ_ Y).hom)).val n ((equiv X x).symm (j.f u)) v =
      (R.model Y y).isMod.act u n v
  ordinary : ∀ {X} (x : HasInverse (F.obj X)) (j : Map (vacuum W) X) (q : 𝟙_ C ≅ F.obj X),
    q.hom = F.unit.hom ≫ F.send j → ∀ {Y M} (y : K.rep Y M) (u : D) (n : ℤ) v,
    (K.read x y y ((q.inv ▷ Y) ≫ (λ_ Y).hom)).val n ((equiv X x).symm (j.f u)) v =
      M.isMod.act u n v

#print axioms iso
end Image
end Ordinary
end MonsterRoute.OppositeTensor
