import OrbitPhase
import ComplementaryAxes
import IntegralOrbit

/-! Ordinary comparison needed beyond the invertible objects. We only
use a tensor product with an invertible first factor. Associativity is
tested on the positive real overlap of two ordinary products. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA Channels Canonical.ZhuTest Products.Clifford
universe v u
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]

structure OrdinaryComparison (R : Realization W C) (S : SimpleScalars C) where
  one : Simple (𝟙_ C)
  rep : C → LWModule W → Prop
  simple : ∀ {X M}, rep X M → Simple X ∧ M.IsIrreducibleLW
  cover : ∀ M : LWModule W, M.IsIrreducibleLW → ∃ X, rep X M
  model : ∀ X : C, Simple X → ∃ M, rep X M
  vacuum : ∀ {X M}, rep X M → (HasVacuum M ↔ Nonempty (X ≅ 𝟙_ C))
  read : ∀ {A X Y M N} (a : HasInverse A), rep X M → rep Y N →
    (A ⊗ X ⟶ Y) → Channels.Arrow (R.model A a) M N
  zero : ∀ {A X Y M N} (a : HasInverse A) (x : rep X M) (y : rep Y N), read a x y 0 = 0
  onto : ∀ {A X Y M N} (a : HasInverse A) (x : rep X M) (y : rep Y N),
    Function.Surjective (read a x y)
  scales : ∀ {A X Y M N} (a : HasInverse A) (x : rep X M) (y : rep Y N)
    (f : A ⊗ X ⟶ Y) (s : End (𝟙_ C)) n u v,
    (read a x y (act s _ ≫ f)).val n u v = S.value s • (read a x y f).val n u v
  exchange : ∀ {A X Y M N} (a : HasInverse A) (x : rep X M) (y : rep Y N) (f : A ⊗ X ⟶ Y),
    ∃ I : Channels.Arrow M (R.model A a) N,
      Exchanged (A:=R.model A a) (B:=M) (P:=N) (read a x y f).val I.val ∧
      Exchanged (A:=M) (B:=R.model A a) (P:=N) I.val (read a x y (loop A X ≫ f)).val
  associate : ∀ {A B X Y P Z M N L} (a : HasInverse A) (b : HasInverse B)
    (x : rep X M) (y : rep Y N) (p : HasInverse P) (z : rep Z L)
    (i : A ⊗ B ⟶ P) (j : P ⊗ X ⟶ Y) (k : B ⊗ X ⟶ Z) (l : A ⊗ Z ⟶ Y),
    (i ▷ X) ≫ j = (α_ A B X).hom ≫ (A ◁ k) ≫ l →
    Channels.Arrow.Associates (R.read a b p i) (read p x y j) (read b x z k) (read a z y l)

namespace OrdinaryComparison
variable {R : Realization W C} {S : SimpleScalars C} (K : OrdinaryComparison R S)
    {A X Y : C} {M N : LWModule W} (a : HasInverse A) (x : K.rep X M) (y : K.rep Y N)

theorem support (f : A ⊗ X ⟶ Y) {p : ℂ} (h : S.Pair A X p) (n : ℂ)
    (ne : phase n ≠ p) (u v) : (K.read a x y f).val n u v = 0 := by
  obtain ⟨s,rfl,e⟩ := h
  obtain ⟨I,g,t⟩ := K.exchange a x y f
  rw [e] at t
  exact eigen_support g t (K.scales a x y f s) n ne u v

include x y in
theorem linked (h : IntegralLink (R.model A a) M N) :
    loop A X = 𝟙 _ ∧ Nonempty (A ⊗ X ≅ Y) := by
  obtain ⟨I,k,u,v,nz⟩ := h
  obtain ⟨f,rfl⟩ := K.onto a x y I
  obtain ⟨p,t⟩ := S.exists_pair a (K.simple x).1
  have e : phase k = p := Classical.byContradiction fun ne => nz (K.support a x y f t k ne u v)
  have z : p = 1 := e.symm.trans ((phase_integral _).mpr ⟨k,rfl⟩)
  rw [z] at t
  refine ⟨S.pair_one.mp t,?_⟩
  have n : f ≠ 0 := by
    rintro rfl
    rw [K.zero] at nz
    exact nz rfl
  obtain ⟨_,⟨i⟩⟩ := a
  let _ := iso_of_return i (K.simple x).1 (K.simple y).1 f n
  exact ⟨asIso f⟩

#print axioms linked
end OrdinaryComparison
end MonsterRoute.OppositeTensor
