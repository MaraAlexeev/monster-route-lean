import PhaseProduct
import Mathlib.CategoryTheory.Simple

/-! Extract a categorical axis from an ordinary commutative algebra
object and split summands closed under its multiplication. Right
exactness is needed only for epimorphisms to the tensor unit. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
universe v u
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

structure ProductObject (T : C) where
  one : 𝟙_ C ⟶ T
  mul : T ⊗ T ⟶ T
  left : (one ▷ T) ≫ mul = (λ_ T).hom
  right : (T ◁ one) ≫ mul = (ρ_ T).hom
  assoc : (mul ▷ T) ≫ mul = (α_ T T T).hom ≫ (T ◁ mul) ≫ mul
  comm : (β_ T T).hom ≫ mul = mul

structure Pieces {T : C} (L : ProductObject T) (G : Type) [AddCommGroup G] where
  obj : G → C
  put : ∀ i, obj i ⟶ T
  get : ∀ i, T ⟶ obj i
  same : ∀ i, put i ≫ get i = 𝟙 _
  unit : 𝟙_ C ≅ obj 0
  base : unit.hom ≫ put 0 = L.one
  closed : ∀ i j k, i+j=k →
    (put i ⊗ₘ put j) ≫ L.mul ≫ get k ≫ put k = (put i ⊗ₘ put j) ≫ L.mul

namespace Pieces
variable {G : Type} [AddCommGroup G] {T : C} {L : ProductObject T} (P : Pieces L G)

theorem cancel (i : G) {X : C} (f g : X ⟶ P.obj i) (h : f ≫ P.put i = g ≫ P.put i) : f=g := by
  have t := congrArg (fun z => z ≫ P.get i) h
  simpa only [Category.assoc,P.same,Category.comp_id] using t

def mul (i j k : G) := (P.put i ⊗ₘ P.put j) ≫ L.mul ≫ P.get k

theorem put_mul (i j k : G) (p : i+j=k) :
    P.mul i j k ≫ P.put k = (P.put i ⊗ₘ P.put j) ≫ L.mul := by
  rw [mul,Category.assoc,Category.assoc,P.closed i j k p]

theorem triple (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    (P.mul i j d ▷ P.obj k) ≫ P.mul d k f =
      (α_ _ _ _).hom ≫ (P.obj i ◁ P.mul j k e) ≫ P.mul i e f := by
  apply P.cancel f
  simp only [Category.assoc,P.put_mul _ _ _ r,P.put_mul _ _ _ t]
  have left {X Y : C} (u : X ⟶ T ⊗ T) (v : Y ⟶ T) :
      ((u ≫ L.mul) ⊗ₘ v) = (u ⊗ₘ v) ≫ L.mul ▷ T := by
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
  have right {X Y : C} (u : X ⟶ T) (v : Y ⟶ T ⊗ T) :
      (u ⊗ₘ (v ≫ L.mul)) = (u ⊗ₘ v) ≫ T ◁ L.mul := by
    rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]
  rw [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,P.put_mul _ _ _ p,P.put_mul _ _ _ q,
    Category.id_comp,Category.id_comp,left,right,Category.assoc,L.assoc,
    associator_naturality_assoc,Category.assoc]

def axis : Phases C G where
  obj := P.obj
  one := P.unit
  mul i j k _ := P.mul i j k
  left := by
    intro i
    apply P.cancel i
    rw [Category.assoc,P.put_mul _ _ _ (zero_add _),← tensorHom_id,
      tensorHom_comp_tensorHom_assoc,P.base,Category.id_comp]
    rw [← leftUnitor_naturality,← L.left]
    rw [← id_tensorHom,← tensorHom_id,tensorHom_comp_tensorHom_assoc,Category.id_comp,Category.comp_id]
  right := by
    intro i
    apply P.cancel i
    rw [Category.assoc,P.put_mul _ _ _ (add_zero _),← id_tensorHom,
      tensorHom_comp_tensorHom_assoc,P.base,Category.id_comp]
    rw [← rightUnitor_naturality,← L.right]
    rw [← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,Category.id_comp,Category.comp_id]
  assoc _ _ _ _ _ _ := P.triple _ _ _ _ _ _
  comm := by
    intro i j k p q
    apply P.cancel k
    rw [Category.assoc,P.put_mul _ _ _ p,P.put_mul _ _ _ q,← BraidedCategory.braiding_naturality_assoc,L.comm]

theorem onto [Abelian C] (one : Simple (𝟙_ C))
    (exactness : ∀ {X : C} (f : X ⟶ 𝟙_ C), Epi f → ∀ Y, Epi (Y ◁ f))
    (live : ∀ i j, i+j=0 → P.mul i j 0 ≠ 0) : P.axis.Onto := by
  intro i j p
  have ne : P.axis.eval i j p ≠ 0 := by
    intro z
    have h := congrArg (fun f => f ≫ P.unit.hom) z
    apply live i j p
    change (P.mul i j 0 ≫ P.unit.inv) ≫ P.unit.hom = 0 ≫ P.unit.hom at h
    simpa using h
  have e := epi_of_nonzero_to_simple ne
  exact ⟨e,exactness _ e⟩

#print axioms axis
#print axioms onto
end Pieces
end MonsterRoute.OppositeTensor
