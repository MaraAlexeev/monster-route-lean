import OrdinaryDictionary
import AmbientAssociation

/-! Ordinary tensor comparison in its original carriers.
Every condition concerns module theory over a single VOA. There are
no extension, grading symmetry or twisted module hypotheses. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Channels VOA.Huang.MatrixCoeff
universe v u
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C]

abbrev Arrow (A B P : Ordinary W) := ↥(intertwiningSpace A.act B.act P.act)

def Agree {A B X Y P Z : Ordinary W}
    (i : Arrow A B P) (j : Arrow P X Y) (k : Arrow B X Z) (l : Arrow A Z Y) : Prop :=
  ∀ {a : A.V} {b : B.V} {x : X.V} {α β γ : ℂ},
    a ∈ A.act.weight α → b ∈ B.act.weight β → x ∈ X.act.weight γ →
    ∀ (f : Y.V →ₗ[ℂ] ℂ) (σ : ℂ) (t : ℝ), 1 < t → t < 3/2 →
      complete (fun n => prodCoeff l.val k.val f a b x n (σ-n)) t =
        complete (fun n => iterCoeff j.val i.val f a b x n (σ-n)) ((t:ℂ)-1)

structure Correspondence (W : VertexOperatorAlgebra D) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C] [Linear ℂ C] where
  obj : Ordinary W → C
  send : ∀ {X Y}, Map X Y → (obj X ⟶ obj Y)
  id : ∀ X, send (ident X) = 𝟙 _
  comp : ∀ {X Y Z} (f : Map X Y) (g : Map Y Z), send (f.thenMap g) = send f ≫ send g
  full : ∀ X Y, Function.Bijective (send (X:=X) (Y:=Y))
  unit : 𝟙_ C ≅ obj (vacuum W)
  one : Simple (𝟙_ C)
  small : ∀ X : C, Simple X → FiniteDimensional ℂ (X ⟶ X)
  simple : ∀ M : LWModule W, M.IsIrreducibleLW → Simple (obj (ofLW M))
  all : ∀ X, Simple X → ∃ M : LWModule W, M.IsIrreducibleLW ∧ Nonempty (obj (ofLW M) ≅ X)
  exactness : ∀ {X : C} (f : X ⟶ 𝟙_ C), Epi f → ∀ Y, Epi (Y ◁ f)
  read : ∀ {A B P}, (obj A ⊗ obj B ⟶ obj P) ≃ Arrow A B P
  scale : ∀ {X Y Z} (f : obj X ⊗ obj Y ⟶ obj Z) (c : ℂ) n x y,
    (read (c • f)).val n x y = c • (read f).val n x y
  inputs : ∀ {X X' Y Y' Z} (a : Map X X') (b : Map Y Y') (f : obj X' ⊗ obj Y' ⟶ obj Z) n x y,
    (read ((send a ⊗ₘ send b) ≫ f)).val n x y = (read f).val n (a.f x) (b.f y)
  output : ∀ {X Y Z Z'} (f : obj X ⊗ obj Y ⟶ obj Z) (h : Map Z Z') n x y,
    (read (f ≫ send h)).val n x y = h.f ((read f).val n x y)
  action : ∀ X, (read ((unit.inv ▷ obj X) ≫ (λ_ _).hom)).val = moduleModes X.act
  exchange : ∀ {A B P} (f : obj A ⊗ obj B ⟶ obj P) u v n,
    (read ((β_ _ _).hom ≫ f)).val n v u =
      ∑ᶠ j : ℕ, (turn (n+j)/(j.factorial:ℂ)) • (P.act.Lm1^j) ((read f).val (n+j) u v)
  associate : ∀ {A B X Y P Z}
    (i : obj A ⊗ obj B ⟶ obj P) (j : obj P ⊗ obj X ⟶ obj Y)
    (k : obj B ⊗ obj X ⟶ obj Z) (l : obj A ⊗ obj Z ⟶ obj Y),
    ((i ▷ obj X) ≫ j = (α_ _ _ _).hom ≫ (obj A ◁ k) ≫ l) ↔
      Agree (read i) (read j) (read k) (read l)

namespace Correspondence
variable (T : Correspondence W C)

def image : Image W C where
  obj := T.obj
  send := T.send
  id := T.id
  comp := T.comp
  unit := T.unit
  coefficient f n l x y := if l=0 then (T.read f).val n x y else 0
  faithful := by
    intro X Y Z f g h
    apply T.read.injective
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simpa using h n 0 x y
  zero := by
    intro X Y Z n l x y
    have h := T.scale (0 : T.obj X ⊗ T.obj Y ⟶ T.obj Z) 0 n x y
    rw [zero_smul,zero_smul] at h
    simp [h]
  inputs := by intros;split <;> first | rfl | apply T.inputs
  output := by intros;split <;> first | apply T.output | exact (map_zero _).symm
  exactness := T.exactness

def dictionary : Dictionary T.image where
  one := T.one
  small := T.small
  full := T.full
  simple := T.simple
  all := T.all
  read _ _ _ := T.read
  value _ _ _ _ _ _ _ := rfl
  scales := T.scale
  vacuum := by
    intro X k u x
    change (T.read ((T.unit.inv ▷ T.obj X) ≫ (λ_ _).hom)).val k u x = _
    rw [T.action,moduleModes_apply_intCast]
    rfl
  exchange _ _ _ f := T.exchange f
  associate _ _ _ _ _ _ i j k l := (T.associate i j k l).mp

#print axioms dictionary
end Correspondence
end MonsterRoute.OppositeTensor.Ordinary
end

/-! Construct the commutative algebra of an actual strongly finite
extension over any conformal subtheory with ordinary tensor comparison.
Association follows from Jacobi and the regular ordinary equations
on the extension itself. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Canonical.Quartic
universe v u
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C] {X : Ordinary W} {H : VertexOperatorAlgebra X.V}

namespace Restriction
variable (E : Restriction X H) (T : Correspondence W C)

def productArrow : Arrow X X X := ⟨moduleModes (adjointModule H),E.product⟩

def mul : T.obj X ⊗ T.obj X ⟶ T.obj X := T.read.symm E.productArrow

theorem read : T.read (E.mul T) = E.productArrow := Equiv.apply_symm_apply _ _

private theorem ext {i j : T.obj X ⊗ T.obj X ⟶ T.obj X}
    (h : ∀ n u v, (T.read i).val n u v = (T.read j).val n u v) : i=j := by
  apply T.read.injective
  exact Subtype.ext (funext fun n => LinearMap.ext fun u => LinearMap.ext (h n u))

theorem comm : (β_ _ _).hom ≫ E.mul T = E.mul T := by
  apply ext T
  intro n v u
  rw [T.exchange,E.read]
  exact (E.exchange u v n).symm

theorem assoc (s : StronglyFinite H) :
    (E.mul T ▷ _) ≫ E.mul T = (α_ _ _ _).hom ≫ (_ ◁ E.mul T) ≫ E.mul T := by
  apply (T.associate _ _ _ _).mpr
  rw [E.read]
  intro a b x i j k A B X f σ t lo hi
  exact AmbientSeries.complex_agreement s (E.weight A) (E.weight B) (E.weight X) f σ t lo hi

variable (j : Map (vacuum W) X) (hj : j.f = E.j.f)

include hj in
theorem left : ((T.unit.hom ≫ T.send j) ▷ T.obj X) ≫ E.mul T = (λ_ _).hom := by
  have e : (T.send j ⊗ₘ T.send (ident X)) ≫ E.mul T =
      (T.unit.inv ▷ T.obj X) ≫ (λ_ _).hom := by
    apply T.read.injective
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    rw [T.inputs,T.action,E.read]
    change moduleModes (adjointModule H) n (j.f u) x = moduleModes X.act n u x
    rw [hj]
    by_cases h : ∃ k : ℤ, (k:ℂ)=n
    · obtain ⟨k,rfl⟩ := h
      rw [moduleModes_apply_intCast,moduleModes_apply_intCast]
      exact (E.act u k x).symm
    · rw [moduleModes_of_not_int _ (not_exists.mp h),moduleModes_of_not_int _ (not_exists.mp h)]
      rfl
  rw [T.id,tensorHom_id] at e
  rw [comp_whiskerRight,Category.assoc,e,← Category.assoc,← comp_whiskerRight,
    Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

include hj in
theorem right : (T.obj X ◁ (T.unit.hom ≫ T.send j)) ≫ E.mul T = (ρ_ _).hom := by
  rw [← E.comm T,← id_tensorHom,BraidedCategory.braiding_naturality_assoc,tensorHom_id,
    E.left T j hj,braiding_tensorUnit_right]
  simp

def algebra (hj : j.f = E.j.f) (s : StronglyFinite H) : ProductObject (T.obj X) where
  one := T.unit.hom ≫ T.send j
  mul := E.mul T
  left := E.left T j hj
  right := E.right T j hj
  assoc := E.assoc T s
  comm := E.comm T

#print axioms algebra
end Restriction

theorem Correspondence.extensionLaw {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] [Abelian B] [Linear ℂ B] (T : Correspondence W B) : ExtensionLaw T.image := by
  intro X H h j f e act
  let E : Restriction X H := ⟨j,act⟩
  refine ⟨E.algebra T f e h.2.1.toStronglyFinite,rfl,?_,?_⟩
  · intro k x y
    change (T.read (E.mul T)).val k x y = H.smul x k y
    rw [E.read]
    exact moduleModes_apply_intCast (adjointModule H) k x y
  · intro n l off x y
    change (if l=0 then (T.read (E.mul T)).val n x y else 0) = 0
    split
    · rename_i h
      rw [E.read]
      change moduleModes (adjointModule H) n x y = 0
      rw [moduleModes_of_not_int _ (fun k t => ((off k).resolve_right (not_not.mpr h)) t.symm)]
      rfl
    · rfl

def HasCorrespondence (W : VertexOperatorAlgebra D) : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C)
    (_b : BraidedCategory C) (_ab : Abelian C) (_l : Linear ℂ C)
    (_p : MonoidalPreadditive C) (_t : MonoidalLinear ℂ C), Nonempty (Correspondence W C)

theorem HasCorrespondence.tensor (h : HasCorrespondence W) : TensorTheory W := by
  obtain ⟨C,c,m,b,ab,l,p,t,⟨T⟩⟩ := h
  exact ⟨C,c,m,b,ab,l,p,t,T.image,⟨T.dictionary⟩,T.extensionLaw⟩

#print axioms HasCorrespondence.tensor
end MonsterRoute.OppositeTensor.Ordinary
end
