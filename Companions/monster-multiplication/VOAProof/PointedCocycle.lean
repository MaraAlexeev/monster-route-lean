import ProjectiveFields
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-! Record the scalar of a change of tensor coordinates. Relations
compose and tensor, so equality of paths in the category gives equality
of the corresponding sums in the additive group of complex units. -/
noncomputable section
namespace MonsterRoute.Gluing.Pointed
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]

abbrev Product (X : G → C) := ∀ i j k, i+j=k → (X i ⊗ X j ≅ X k)

variable {X : G → C} {A B D T : C} {x y z : G}

def join (m : Product X) (p : A ≅ X x) (q : B ≅ X y) (h : x+y=z) : A ⊗ B ≅ X z :=
  (p ⊗ᵢ q) ≪≫ m _ _ _ h

def Rel (f : A ⟶ B) (p : A ≅ T) (q : B ≅ T) (a : Phase) : Prop :=
  f ≫ q.hom = scalar a • p.hom

namespace Rel
variable {f : A ⟶ B} {g : B ⟶ D} {p : A ≅ T} {q : B ≅ T} {r : D ≅ T} {a b : Phase}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
theorem comp (h : Rel f p q a) (k : Rel g q r b) : Rel (f ≫ g) p r (a+b) := by
  unfold Rel at *
  rw [Category.assoc,k,Linear.comp_smul,h,smul_smul,mul_comm,scalar_add]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
theorem inverse {i : A ≅ B} (h : Rel i.hom p q a) : Rel i.inv q p (-a) := by
  unfold Rel at *
  apply (cancel_epi i.hom).mp
  rw [Iso.hom_inv_id_assoc,Linear.comp_smul,h,smul_smul,← scalar_add,neg_add_cancel,
    scalar_zero,one_smul]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
theorem unique (nz : 𝟙 T ≠ 0) (h : Rel f p q a) (k : Rel f p q b) : a = b := by
  have n : p.hom ≠ 0 := fun e => nz (by rw [← p.inv_hom_id,e];simp)
  have t := smul_left_injective ℂ n (h.symm.trans k)
  exact congrArg Additive.ofMul (Units.ext t)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
theorem exists_scalar (nz : 𝟙 T ≠ 0) (line : ∀ f : T ⟶ T, ∃ a : ℂ, f = a • 𝟙 T)
    (i : A ≅ B) (p : A ≅ T) (q : B ≅ T) : ∃ a, Rel i.hom p q a := by
  let j := p.symm ≪≫ i ≪≫ q
  obtain ⟨r,h⟩ := line j.hom
  have n : r ≠ 0 := fun e => nz (by rw [← j.hom_inv_id,h,e,zero_smul];simp)
  refine ⟨Additive.ofMul (Units.mk0 r n),?_⟩
  change i.hom ≫ q.hom = r • p.hom
  have eq := congrArg (p.hom ≫ ·) h
  simpa only [j,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc,Linear.comp_smul,
    Category.comp_id] using eq

omit [BraidedCategory C] in
theorem right (m : Product X) {p : A ≅ X x} {q : B ≅ X x} (h : Rel f p q a)
    (t : D ≅ X y) (e : x+y=z) :
    Rel (f ▷ D) (join m p t e) (join m q t e) a := by
  change (f ▷ D) ≫ (q.hom ⊗ₘ t.hom) ≫ _ = scalar a • ((p.hom ⊗ₘ t.hom) ≫ _)
  rw [← tensorHom_id,← Category.assoc,tensorHom_comp_tensorHom,Category.id_comp,
    show f ≫ q.hom = _ from h,MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp,Linear.smul_comp,← MonoidalCategory.tensorHom_def]

omit [BraidedCategory C] in
theorem left (m : Product X) {p : A ≅ X x} {q : B ≅ X x} (h : Rel f p q a)
    (t : D ≅ X y) (e : y+x=z) :
    Rel (D ◁ f) (join m t p e) (join m t q e) a := by
  change (D ◁ f) ≫ (t.hom ⊗ₘ q.hom) ≫ _ = scalar a • ((t.hom ⊗ₘ p.hom) ≫ _)
  rw [← id_tensorHom,← Category.assoc,tensorHom_comp_tensorHom,Category.id_comp,
    show f ≫ q.hom = _ from h,MonoidalCategory.tensorHom_def,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,← MonoidalCategory.tensorHom_def]

end Rel
#print axioms Rel.exists_scalar
end MonsterRoute.Gluing.Pointed
end

/-! Choose comparison scalars with the associator directed from
left to right. In the skew convention the arguments of the braiding
are reversed and its scalar is negated. -/
noncomputable section
namespace MonsterRoute.Gluing.Pointed
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]
variable {X : G → C} (m : Product X)

def iter (x y z a t : G) (h : x+y=a) (k : a+z=t) :=
  (m x y a h ⊗ᵢ Iso.refl (X z)) ≪≫ m a z t k

def prod (x y z b t : G) (h : y+z=b) (k : x+b=t) :=
  (Iso.refl (X x) ⊗ᵢ m y z b h) ≪≫ m x b t k

structure Scalars (m : Product X) where
  F : G → G → G → Phase
  O : G → G → Phase
  assoc : ∀ x y z a b t (h : x+y=a) (k : y+z=b) (l : a+z=t) (r : x+b=t),
    Rel (α_ (X x) (X y) (X z)).hom (iter m x y z a t h l) (prod m x y z b t k r) (F x y z)
  swap : ∀ x y t (h : x+y=t) (k : y+x=t),
    Rel (β_ (X y) (X x)).hom (m y x t k) (m x y t h) (-O x y)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem choose (nz : ∀ i, 𝟙 (X i) ≠ 0)
    (line : ∀ i (f : X i ⟶ X i), ∃ a : ℂ, f = a • 𝟙 (X i)) :
    Nonempty (Scalars m) := by
  classical
  have f (x y z) := Rel.exists_scalar (nz (x+(y+z))) (line _) (α_ (X x) (X y) (X z))
    (iter m x y z _ _ rfl (add_assoc _ _ _)) (prod m x y z _ _ rfl rfl)
  have o (x y) := Rel.exists_scalar (nz (x+y)) (line _) (β_ (X y) (X x))
    (m _ _ _ (add_comm y x)) (m _ _ _ rfl)
  refine ⟨⟨fun x y z => (f x y z).choose,fun x y => -(o x y).choose,?_,?_⟩⟩
  · intro x y z a b t h k _ r
    subst a b
    subst r
    exact (f x y z).choose_spec
  · intro x y t h k
    subst t
    rw [neg_neg]
    exact (o x y).choose_spec

namespace Scalars
variable {m} (s : Scalars m) {A B D : C} {x y z : G}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem associate (p : A ≅ X x) (q : B ≅ X y) (r : D ≅ X z)
    {a b t : G} (h : x+y=a) (k : y+z=b) (l : a+z=t) (v : x+b=t) :
    Rel (α_ A B D).hom (join m (join m p q h) r l) (join m p (join m q r k) v) (s.F x y z) := by
  have e := s.assoc x y z a b t h k l v
  change (α_ (X x) (X y) (X z)).hom ≫ (𝟙 _ ⊗ₘ (m y z b k).hom) ≫ _ =
    scalar _ • (((m x y a h).hom ⊗ₘ 𝟙 _) ≫ _) at e
  change (α_ A B D).hom ≫ (p.hom ⊗ₘ ((q.hom ⊗ₘ r.hom) ≫ (m y z b k).hom)) ≫ _ =
    scalar _ • ((((p.hom ⊗ₘ q.hom) ≫ (m x y a h).hom) ⊗ₘ r.hom) ≫ _)
  have t1 := congrArg (((p.hom ⊗ₘ q.hom) ⊗ₘ r.hom) ≫ ·) e
  rw [associator_naturality_assoc,Linear.comp_smul,← Category.assoc (p.hom ⊗ₘ _),
    ← Category.assoc ((_ ⊗ₘ _) ⊗ₘ _),tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    Category.comp_id,Category.comp_id] at t1
  exact t1

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem braid (p : A ≅ X x) (q : B ≅ X y)
    {t : G} (h : x+y=t) (k : y+x=t) :
    Rel (β_ A B).hom (join m p q h) (join m q p k) (-s.O y x) := by
  change (β_ A B).hom ≫ (q.hom ⊗ₘ p.hom) ≫ _ = scalar _ • ((p.hom ⊗ₘ q.hom) ≫ _)
  rw [← braiding_naturality_assoc,show (β_ (X x) (X y)).hom ≫ _ = _ from s.swap y x t k h,
    Linear.comp_smul]

end Scalars
#print axioms choose
end MonsterRoute.Gluing.Pointed
end

/-! Read the pentagon and both hexagons in tensor coordinates. -/
noncomputable section
namespace MonsterRoute.Gluing.Pointed
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]
namespace Scalars
variable {X : G → C} {m : Product X} (s : Scalars m) (nz : ∀ i, 𝟙 (X i) ≠ 0)

include nz

theorem pent (x y z t : G) :
    s.F x y z + s.F x (y+z) t + s.F y z t = s.F (x+y) z t + s.F x y (z+t) := by
  let a := Iso.refl (X x)
  let b := Iso.refl (X y)
  let c := Iso.refl (X z)
  let d := Iso.refl (X t)
  let ab := join m a b rfl
  let bc := join m b c rfl
  let cd := join m c d rfl
  have l := (s.associate a b c rfl rfl (add_assoc _ _ _) rfl).right m d
    (show x+(y+z)+t=x+(y+(z+t)) by abel)
  have q := s.associate a bc d rfl (add_assoc _ _ _)
    (show x+(y+z)+t=x+(y+(z+t)) by abel) rfl
  have r := (s.associate b c d rfl rfl (add_assoc _ _ _) rfl).left m a rfl
  have i := s.associate ab c d (add_assoc _ _ _) rfl
    (show x+(y+z)+t=x+(y+(z+t)) by abel) (add_assoc _ _ _)
  have j := s.associate a b cd rfl rfl (add_assoc _ _ _) rfl
  have long := (l.comp q).comp r
  rw [Category.assoc,MonoidalCategory.pentagon] at long
  exact long.unique (nz _) (i.comp j)

theorem left (x y z : G) :
    s.O (x+y) z = s.O x z + s.O y z + s.F x y z + s.F z x y - s.F x z y := by
  let a := Iso.refl (X z)
  let b := Iso.refl (X x)
  let c := Iso.refl (X y)
  let bc := join m b c rfl
  have l := s.associate a b c rfl rfl (add_assoc _ _ _) rfl
  have q := s.braid a bc rfl (add_comm _ _)
  have r := s.associate b c a rfl rfl (add_comm (x+y) z)
    (show x+(y+z)=z+(x+y) by abel)
  have i := (s.braid a b rfl (add_comm _ _)).right m c (add_assoc _ _ _)
  have j := s.associate b a c (add_comm _ _) (add_comm z y) (add_assoc _ _ _)
    (show x+(y+z)=z+(x+y) by abel)
  have k := (s.braid a c (add_comm z y) rfl).left m b
    (show x+(y+z)=z+(x+y) by abel)
  have long := l.comp (q.comp r)
  rw [hexagon_forward] at long
  have e := long.unique (nz _) (i.comp (j.comp k))
  linear_combination (norm := abel) -e

theorem right (x y z : G) :
    s.O x (y+z) = s.O x y + s.O x z + s.F y x z - s.F x y z - s.F y z x := by
  let a := Iso.refl (X y)
  let b := Iso.refl (X z)
  let c := Iso.refl (X x)
  let ab := join m a b rfl
  have l := (s.associate a b c rfl rfl (add_assoc _ _ _) rfl).inverse
  have q := s.braid ab c (add_assoc _ _ _) (show x+(y+z)=y+(z+x) by abel)
  have r := (s.associate c a b rfl rfl
    (show x+y+z=y+(z+x) by abel) (show x+(y+z)=y+(z+x) by abel)).inverse
  have i := (s.braid b c rfl (add_comm _ _)).left m a rfl
  have j := (s.associate a c b (add_comm _ _) (add_comm _ _)
    (show x+y+z=y+(z+x) by abel) rfl).inverse
  have k := (s.braid a c (add_comm _ _) rfl).right m b
    (show x+y+z=y+(z+x) by abel)
  have long := l.comp (q.comp r)
  rw [hexagon_reverse] at long
  have e := long.unique (nz _) (i.comp (j.comp k))
  linear_combination (norm := abel) -e

#print axioms pent
#print axioms left
#print axioms right
end Scalars
end MonsterRoute.Gluing.Pointed
end

/-! Unit normalization and the abelian cocycle of a pointed family.
The equality proofs in the interface let either bracketing use the
same output directly. No skeletal or strict monoidal model is needed. -/
noncomputable section
namespace MonsterRoute.Gluing.Pointed
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
universe v u w
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]
variable {X : G → C} {m : Product X}

namespace Scalars
variable (s : Scalars m)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem middle (nz : ∀ i, 𝟙 (X i) ≠ 0) (unit : (𝟙_ C) ≅ X 0)
    (left : ∀ i, (unit.hom ⊗ₘ 𝟙 (X i)) ≫ (m 0 i i (zero_add i)).hom = (λ_ (X i)).hom)
    (right : ∀ i, (𝟙 (X i) ⊗ₘ unit.hom) ≫ (m i 0 i (add_zero i)).hom = (ρ_ (X i)).hom)
    (x y : G) : s.F x 0 y = 0 := by
  have e := s.associate (Iso.refl (X x)) unit (Iso.refl (X y)) (add_zero x) (zero_add y) rfl rfl
  apply e.unique (nz _)
  change (α_ (X x) (𝟙_ C) (X y)).hom ≫
    (𝟙 _ ⊗ₘ ((unit.hom ⊗ₘ 𝟙 _) ≫ (m 0 y y (zero_add y)).hom)) ≫ _ =
    scalar 0 • ((((𝟙 _ ⊗ₘ unit.hom) ≫ (m x 0 x (add_zero x)).hom) ⊗ₘ 𝟙 _) ≫ _)
  rw [left,right,scalar_zero,one_smul,id_tensorHom,tensorHom_id,triangle_assoc]

def toCocycle (nz : ∀ i, 𝟙 (X i) ≠ 0) (mid : ∀ x y, s.F x 0 y = 0) :
    Cocycle G Phase := by
  have first (x y) : s.F 0 x y = 0 := by
    have e := s.pent nz 0 0 x y
    simp only [zero_add,mid,add_zero] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have last (x y) : s.F x y 0 = 0 := by
    have e := s.pent nz x y 0 0
    simp only [add_zero,mid,zero_add] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have unit (x) : s.O x 0 = 0 := by
    have e := s.right nz x 0 0
    simp only [add_zero,first,last,sub_zero] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  exact ⟨s.F,s.O,first,mid,last,unit,s.pent nz,s.right nz,s.left nz⟩

end Scalars

theorem cocycle (X : G → C) (m : Product X) (unit : (𝟙_ C) ≅ X 0)
    (nz : ∀ i, 𝟙 (X i) ≠ 0)
    (scalarEnd : ∀ i (f : X i ⟶ X i), ∃ a : ℂ, f = a • 𝟙 (X i))
    (left : ∀ i, (unit.hom ⊗ₘ 𝟙 (X i)) ≫ (m 0 i i (zero_add i)).hom = (λ_ (X i)).hom)
    (right : ∀ i, (𝟙 (X i) ⊗ₘ unit.hom) ≫ (m i 0 i (add_zero i)).hom = (ρ_ (X i)).hom) :
    ∃ P : Cocycle G Phase,
      (∀ x y z a b t (hxy : x+y=a) (hyz : y+z=b) (haz : a+z=t) (hxb : x+b=t),
        (α_ (X x) (X y) (X z)).hom ≫ (𝟙 _ ⊗ₘ (m y z b hyz).hom) ≫ (m x b t hxb).hom =
          scalar (P.F x y z) • (((m x y a hxy).hom ⊗ₘ 𝟙 _) ≫ (m a z t haz).hom)) ∧
      (∀ x y t (hxy : x+y=t) (hyx : y+x=t),
        (β_ (X y) (X x)).hom ≫ (m x y t hxy).hom = scalar (-P.O x y) • (m y x t hyx).hom) := by
  obtain ⟨s⟩ := choose m nz scalarEnd
  exact ⟨s.toCocycle nz (s.middle nz unit left right),s.assoc,s.swap⟩

#print axioms cocycle
end MonsterRoute.Gluing.Pointed
end
