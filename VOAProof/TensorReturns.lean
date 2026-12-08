import TensorInduce

/-! Prescribing isomorphisms into the ordinary row fixes an entire
action on the chosen objects. Tensor cancellation transports the
free action and fixes each return with its original normalization. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
universe v u w
set_option maxHeartbeats 1600000
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y U V : C}

def collapse (i : Y ⊗ X ≅ 𝟙_ C) (U : C) : Y ⊗ (X ⊗ U) ≅ U :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso i U ≪≫ (λ_ _)

def strip (i : Y ⊗ X ≅ 𝟙_ C) (h : X ⊗ U ⟶ X ⊗ V) : U ⟶ V :=
  (collapse i U).inv ≫ (Y ◁ h) ≫ (collapse i V).hom

theorem strip_left (i : Y ⊗ X ≅ 𝟙_ C) (f : U ⟶ V) : strip i (X ◁ f) = f := by
  unfold strip
  apply (cancel_epi (collapse i U).hom).mp
  rw [Iso.hom_inv_id_assoc]
  simp only [collapse,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
  rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,leftUnitor_naturality]
  simp only [Category.assoc]

theorem cancel_left (i : Y ⊗ X ≅ 𝟙_ C) {f g : U ⟶ V} (e : X ◁ f = X ◁ g) : f = g :=
  (strip_left i f).symm.trans ((congrArg (strip i) e).trans (strip_left i g))

def stripIso (i : Y ⊗ X ≅ 𝟙_ C) (h : X ⊗ U ≅ X ⊗ V) : U ≅ V :=
  (collapse i U).symm ≪≫ whiskerLeftIso Y h ≪≫ collapse i V

theorem lift_back (i : Y ⊗ X ≅ 𝟙_ C) (j : X ⊗ Y ≅ 𝟙_ C) (h : X ⊗ U ≅ X ⊗ V) :
    X ◁ (stripIso i h).hom = h.hom := by
  apply cancel_left j
  apply (cancel_epi (collapse i _).inv).mp
  apply (cancel_mono (collapse i _).hom).mp
  simp only [Category.assoc]
  exact strip_left i (stripIso i h).hom

namespace Phases
variable [BraidedCategory C] {G : Type w} [AddCommGroup G] (A : Phases C G)

def unitAt (X : C) : A.obj 0 ⊗ X ≅ X :=
  whiskerRightIso A.one.symm X ≪≫ (λ_ X)

structure Returns (A : Phases C G) where
  obj : G → C
  back : ∀ i j, i+j=0 → (A.obj i ⊗ obj j ≅ obj 0)
  unit : back 0 0 (zero_add _) = A.unitAt (obj 0)

namespace Returns
variable {A} [Balanced C] (T : Returns A) (a : A.Onto)

def fromZero (i : G) : A.obj i ⊗ T.obj 0 ≅ T.obj i := by
  classical
  by_cases e : i = 0
  · subst i
    exact A.unitAt _
  let _ := A.induced_iso (T.obj 0) a (-i) i 0 (neg_add_cancel i)
  exact stripIso (A.inverse a i)
    (asIso (A.induced (T.obj 0) (-i) i 0 (neg_add_cancel i)) ≪≫
      A.unitAt (T.obj 0) ≪≫ (T.back (-i) i (neg_add_cancel i)).symm)

theorem origin : T.fromZero a 0 = A.unitAt (T.obj 0) := by simp [fromZero]

def move (i j k : G) (p : i+j=k) : A.obj i ⊗ T.obj j ≅ T.obj k := by
  let _ := A.induced_iso (T.obj 0) a i j k p
  exact whiskerLeftIso _ (T.fromZero a j).symm ≪≫
    asIso (A.induced (T.obj 0) i j k p) ≪≫ T.fromZero a k

theorem move_eq (i j k : G) (p : i+j=k) :
    (T.move a i j k p).hom =
      (A.obj i ◁ (T.fromZero a j).inv) ≫ A.induced (T.obj 0) i j k p ≫ (T.fromZero a k).hom := rfl

theorem left (i : G) :
    (T.move a 0 i i (zero_add _)).hom = (A.unitAt (T.obj i)).hom := by
  apply (cancel_epi (A.one.hom ▷ T.obj i)).mp
  rw [move_eq,← whisker_exchange_assoc,← Category.assoc (A.one.hom ▷ _),A.induced_unit]
  simp only [unitAt,Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom]
  rw [leftUnitor_naturality_assoc,Iso.inv_hom_id,Category.comp_id,
    ← Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]

theorem exact_return (i j : G) (p : i+j=0) :
    (T.move a i j 0 p).hom = (T.back i j p).hom := by
  by_cases e : j = 0
  · subst j
    rw [add_zero] at p
    subst i
    rw [T.left,T.unit]
  have z : i = -j := eq_neg_of_add_eq_zero_left p
  subst i
  let d : A.obj (-j) ⊗ A.obj j ≅ 𝟙_ C :=
    (β_ _ _) ≪≫ A.inverse a j
  let _ := A.induced_iso (T.obj 0) a (-j) j 0 p
  have t := lift_back (A.inverse a j) d
    (asIso (A.induced (T.obj 0) (-j) j 0 p) ≪≫ A.unitAt (T.obj 0) ≪≫ (T.back (-j) j p).symm)
  apply (cancel_epi (A.obj (-j) ◁ (T.fromZero a j).hom)).mp
  rw [T.move_eq,T.origin,← Category.assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,
    Category.id_comp]
  have r : (A.obj (-j) ◁ (T.fromZero a j).hom) =
      A.induced (T.obj 0) (-j) j 0 p ≫ (A.unitAt (T.obj 0)).hom ≫ (T.back (-j) j p).inv := by
    unfold fromZero
    rw [dite_eq_right e]
    exact t
  rw [r,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem assoc (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    (A.mul i j d p ▷ T.obj k) ≫ (T.move a d k f r).hom =
      (α_ _ _ _).hom ≫ (A.obj i ◁ (T.move a j k e q).hom) ≫ (T.move a i e f t).hom := by
  simp only [move_eq,whiskerLeft_comp,Category.assoc]
  rw [← whiskerLeft_comp_assoc _ (T.fromZero a e).hom (T.fromZero a e).inv,Iso.hom_inv_id,whiskerLeft_id,Category.id_comp,
    ← whisker_exchange_assoc,← Category.assoc (A.mul i j d p ▷ _),A.induced_assoc (T.obj 0) i j k d e f p q r t]
  monoidal

#print axioms exact_return
#print axioms assoc
end Returns
end Phases
end MonsterRoute.OppositeTensor
