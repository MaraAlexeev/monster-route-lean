import SimpleReturns
import ReturnSupport

/-! Under the full ordinary tensor correspondence the return data
can be given solely as nonzero ordinary intertwiners. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA
universe v u w
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]

structure Realization.Full (R : Realization W C) : Prop where
  simple : Simple (𝟙_ C)
  zero : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P), R.read a b p 0 = 0
  onto : ∀ {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P),
    Function.Surjective (R.read a b p)

theorem simple_inverse (s : Simple (𝟙_ C)) {X : C} (x : HasInverse X) : Simple X := by
  obtain ⟨Y,⟨i⟩⟩ := x
  let e := leftEquiv ((β_ _ _) ≪≫ i) i
  let _ : Simple (X ⊗ 𝟙_ C) := simple_obj e.functor _
  exact Simple.of_iso (ρ_ X).symm

theorem Realization.Full.lift {R : Realization W C} (f : R.Full)
    {A B P : C} (a : HasInverse A) (b : HasInverse B) (p : HasInverse P)
    (I : Channels.Arrow (R.model A a) (R.model B b) (R.model P p)) (h : I ≠ 0) :
    ∃ m : A ⊗ B ≅ P, R.read a b p m.hom = I := by
  obtain ⟨m,e⟩ := f.onto a b p I
  have n : m ≠ 0 := fun z => h (e.symm.trans (by rw [z,f.zero]))
  obtain ⟨_,⟨i⟩⟩ := (show HasInverse A from a)
  let _ := iso_of_return i (simple_inverse f.simple b) (simple_inverse f.simple p) m n
  exact ⟨asIso m,e⟩

namespace Phases
variable {G : Type w} [AddCommGroup G] {A : Phases C G} {a : A.Onto}
    {R : Realization W C}

structure OrdinaryReturns (A : Phases C G) (a : A.Onto) (R : Realization W C) where
  obj : G → C
  inv : ∀ i, HasInverse (obj i)
  back : ∀ i j, i+j=0 → Channels.Arrow (A.row a R i) (R.model (obj j) (inv j)) (R.model (obj 0) (inv 0))
  live : ∀ i j p, back i j p ≠ 0
  unit : back 0 0 (zero_add _) =
    R.read (A.invertible a 0) (inv 0) (inv 0) (A.unitAt (obj 0)).hom

namespace OrdinaryReturns
variable (T : OrdinaryReturns A a R) (f : R.Full)
include f in
theorem lifted : ∃ m : ∀ i j, i+j=0 → (A.obj i ⊗ T.obj j ≅ T.obj 0),
    m 0 0 (zero_add _) = A.unitAt (T.obj 0) ∧
    ∀ i j p, R.read (A.invertible a i) (T.inv j) (T.inv 0) (m i j p).hom = T.back i j p := by
  classical
  have ex (i j : G) (p : i+j=0) : ∃ m : A.obj i ⊗ T.obj j ≅ T.obj 0,
      (∀ e : i=0, ∀ t : j=0, HEq m (A.unitAt (T.obj 0))) ∧
      R.read (A.invertible a i) (T.inv j) (T.inv 0) m.hom = T.back i j p := by
    by_cases e : i=0
    · subst i
      rw [zero_add] at p
      subst j
      exact ⟨_,fun _ _ => HEq.rfl,T.unit.symm⟩
    obtain ⟨m,h⟩ := f.lift _ _ _ (T.back i j p) (T.live i j p)
    exact ⟨m,fun t => (e t).elim,h⟩
  choose m u e using ex
  exact ⟨m,eq_of_heq (u 0 0 _ rfl rfl),e⟩

def returns : Returns A where
  obj := T.obj
  back := (T.lifted f).choose
  unit := (T.lifted f).choose_spec.1

theorem prescribed (i j : G) (p : i+j=0) :
    (T.returns f).prescribed a R (T.inv 0) i j p = T.back i j p :=
  (T.lifted f).choose_spec.2 i j p

#print axioms prescribed
end OrdinaryReturns
end Phases
end MonsterRoute.OppositeTensor
