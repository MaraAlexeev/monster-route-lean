import ProductPaths
import PhaseAxes

/-! The ordinary part of the tensor correspondence on invertible
objects. The two comparison laws in this interface concern the
ambient category. Neither law refers to phases or an extension.
The association law is imposed only on a positive real overlap. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA Channels
universe v u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def HasInverse (X : C) : Prop := ∃ Y, Nonempty (X ⊗ Y ≅ 𝟙_ C)

structure Realization (W : VertexOperatorAlgebra D) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] where
  model : ∀ X : C, HasInverse X → LWModule W
  simple : ∀ X h, (model X h).IsIrreducibleLW
  read : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P),
    (A ⊗ B ⟶ P) → Channels.Arrow (model A a) (model B b) (model P p)
  live : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P)
    (m : A ⊗ B ⟶ P), IsIso m → read a b p m ≠ 0
  exchange : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P)
    (m : A ⊗ B ⟶ P), Exchanged (A:=model A a) (B:=model B b) (P:=model P p)
      (read a b p m).val (read b a p ((β_ B A).hom ≫ m)).val
  associate : ∀ {A B X Z P M : C} (a : HasInverse A) (b : HasInverse B)
    (x : HasInverse X) (z : HasInverse Z) (p : HasInverse P) (d : HasInverse M)
    (i : A ⊗ B ⟶ P) (j : P ⊗ X ⟶ Z) (k : B ⊗ X ⟶ M) (l : A ⊗ M ⟶ Z),
    (i ▷ X) ≫ j = (α_ A B X).hom ≫ (A ◁ k) ≫ l →
    Channels.Arrow.Associates (read a b p i) (read p x z j) (read b x d k) (read a d z l)

namespace Phases
universe w
variable {W : VertexOperatorAlgebra D} {G : Type w} [AddCommGroup G]
    [Balanced C] (A : Phases C G) (a : A.Onto) (R : Realization W C)

include a in
theorem invertible (i : G) : HasInverse (A.obj i) :=
  ⟨_,⟨A.inverse a i⟩⟩

def row (i : G) := R.model (A.obj i) (A.invertible a i)
def field (i j k : G) (p : i+j=k) : Channels.Arrow (A.row a R i) (A.row a R j) (A.row a R k) :=
  R.read (A.invertible a i) (A.invertible a j) (A.invertible a k) (A.mul i j k p)

theorem field_ne (i j k : G) (p : i+j=k) : A.field a R i j k p ≠ 0 :=
  R.live (A.invertible a i) (A.invertible a j) (A.invertible a k) _ (A.strong a i j k p)

theorem exchange (i j k : G) (p : i+j=k) (q : j+i=k) :
    Exchanged (A:=A.row a R i) (B:=A.row a R j) (P:=A.row a R k)
      (A.field a R i j k p).val (A.field a R j i k q).val := by
  have h := R.exchange (A.invertible a i) (A.invertible a j) (A.invertible a k) (A.mul i j k p)
  rw [A.comm j i k q p] at h
  exact h

theorem on_int (i j k : G) (p : i+j=k) (n : ℤ) :
    Channels.Arrow.On (A.field a R i j k p) n := by
  have q := (add_comm j i).trans p
  exact Channels.Arrow.on_int
    (integral (A.field a R i j k p).property (A.field a R j i k q).property
      (A.exchange a R i j k p q) (A.exchange a R j i k q p)) n

theorem associated (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    Channels.Arrow.Associates (A.field a R i j d p) (A.field a R d k f r)
      (A.field a R j k e q) (A.field a R i e f t) :=
  R.associate (A.invertible a i) (A.invertible a j) (A.invertible a k) (A.invertible a f)
    (A.invertible a d) (A.invertible a e) _ _ _ _ (A.assoc i j k d e f p q r t)

#print axioms field_ne
#print axioms on_int
#print axioms associated
end Phases
end MonsterRoute.OppositeTensor
