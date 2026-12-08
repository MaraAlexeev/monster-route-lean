import TensorReturns
import Mathlib.CategoryTheory.Simple

/-! Nonzero maps between simple rows suffice for prescribed
returns. The other rows become invertible as a consequence. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace MonsterRoute.OppositeTensor
universe v u w
set_option maxHeartbeats 1800000
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

def collapseNat (i : Y ⊗ X ≅ 𝟙_ C) : tensorLeft X ⋙ tensorLeft Y ≅ 𝟭 C :=
  NatIso.ofComponents (collapse i) (fun {U V} f => by
    change (Y ◁ (X ◁ f)) ≫ (collapse i V).hom = (collapse i U).hom ≫ f
    apply (cancel_epi (collapse i U).inv).mp
    rw [Iso.inv_hom_id_assoc]
    exact strip_left i f)

def leftEquiv (i : Y ⊗ X ≅ 𝟙_ C) (j : X ⊗ Y ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y) (collapseNat i).symm (collapseNat j)

variable [BraidedCategory C] [Abelian C]

theorem iso_of_return (i : X ⊗ Y ≅ 𝟙_ C) {P Q : C}
    (p : Simple P) (q : Simple Q) (f : X ⊗ P ⟶ Q) (ne : f ≠ 0) : IsIso f := by
  let t := leftEquiv ((β_ _ _) ≪≫ i) i
  let _ : Simple (X ⊗ P) := simple_obj t.functor P
  let _ := epi_of_nonzero_to_simple ne
  exact isIso_of_epi_of_nonzero ne

namespace Phases
variable {G : Type w} [AddCommGroup G] {A : Phases C G}

structure RawReturns (A : Phases C G) where
  obj : G → C
  simple : ∀ i, Simple (obj i)
  back : ∀ i j, i+j=0 → (A.obj i ⊗ obj j ⟶ obj 0)
  live : ∀ i j p, back i j p ≠ 0
  unit : back 0 0 (zero_add _) = (A.unitAt (obj 0)).hom

def RawReturns.make (T : RawReturns A) (a : A.Onto) : Returns A where
  obj := T.obj
  back := fun i j p => @asIso _ _ _ _ _
    (iso_of_return (A.inverse a i) (T.simple j) (T.simple 0) _ (T.live i j p))
  unit := Iso.ext T.unit

theorem onto_of_live (one : Simple (𝟙_ C))
    (live : ∀ i j p, A.eval i j p ≠ 0)
    (exact : ∀ X : C, (tensorLeft X).PreservesEpimorphisms) : A.Onto := by
  intro i j p
  let _ := epi_of_nonzero_to_simple (live i j p)
  exact ⟨by infer_instance,fun X => (tensorLeft X).map_epi _⟩

#print axioms RawReturns.make
#print axioms onto_of_live
end Phases
end MonsterRoute.OppositeTensor
