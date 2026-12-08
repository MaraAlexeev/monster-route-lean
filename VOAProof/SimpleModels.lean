import FullReturns
import RestrictArrow

/-! Identifying a simple ordinary module by a nonzero arrow
with invertible first and last modules. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
open VOA
universe v u
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]

/-- Ordinary simple modules give simple objects. Nonzero ordinary fusion
to an invertible output gives nonzero categorical fusion. When the object
is invertible its chosen model represents the original module. -/
def Realization.Simples (R : Realization W C) : Prop :=
  ∀ M : LWModule W, M.IsIrreducibleLW → ∃ X : C, Simple X ∧
    (∀ {A P : C} (a : HasInverse A) (p : HasInverse P),
      ∀ J : Channels.Arrow (R.model A a) M (R.model P p), J ≠ 0 → ∃ f : A ⊗ X ⟶ P, f ≠ 0) ∧
    (∀ x : HasInverse X, ∃ e : (R.model X x).carrier ≃ₗ[ℂ] M.carrier,
      Channels.Respects (R.model X x).isMod M.isMod e.toLinearMap)

theorem Realization.model_of_arrow {R : Realization W C} (s : R.Simples) (f : R.Full)
    {M : LWModule W} (m : M.IsIrreducibleLW) {A P : C} (a : HasInverse A) (p : HasInverse P)
    (J : Channels.Arrow (R.model A a) M (R.model P p)) (h : J ≠ 0) :
    ∃ X : C, ∃ x : HasInverse X, ∃ e : (R.model X x).carrier ≃ₗ[ℂ] M.carrier,
      Channels.Respects (R.model X x).isMod M.isMod e.toLinearMap := by
  obtain ⟨X,t,l,r⟩ := s M m
  obtain ⟨g,ne⟩ := l a p J h
  obtain ⟨Y,⟨i⟩⟩ := (show HasInverse A from a)
  obtain ⟨Z,⟨j⟩⟩ := (show HasInverse P from p)
  let _ := iso_of_return i t (simple_inverse f.simple p) g ne
  let u := (β_ _ _) ≪≫ i
  let v := (collapse u X).symm ≪≫ whiskerLeftIso Y (asIso g)
  have x : HasInverse X := ⟨_,⟨whiskerRightIso v _ ≪≫ inverseProduct u j⟩⟩
  exact ⟨X,x,r x⟩

#print axioms Realization.model_of_arrow
end MonsterRoute.OppositeTensor
