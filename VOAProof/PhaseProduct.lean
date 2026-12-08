import CoprimeBraiding

/-! Products supplied by a graded commutative extension. Epimorphisms
are required only for opposite grades and their left tensors. The
remaining products are forced to be isomorphisms by associativity. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
namespace MonsterRoute.OppositeTensor
universe v u w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]

structure Phases (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (G : Type w) [AddCommGroup G] where
  obj : G → C
  one : 𝟙_ C ≅ obj 0
  mul : ∀ i j k, i+j=k → (obj i ⊗ obj j ⟶ obj k)
  left : ∀ i, (one.hom ▷ obj i) ≫ mul 0 i i (zero_add i) = (λ_ (obj i)).hom
  right : ∀ i, (obj i ◁ one.hom) ≫ mul i 0 i (add_zero i) = (ρ_ (obj i)).hom
  assoc : ∀ i j k a b c (p : i+j=a) (q : j+k=b) (r : a+k=c) (t : i+b=c),
      (mul i j a p ▷ obj k) ≫ mul a k c r =
        (α_ (obj i) (obj j) (obj k)).hom ≫ (obj i ◁ mul j k b q) ≫ mul i b c t
  comm : ∀ i j k (p : i+j=k) (q : j+i=k),
      (β_ (obj i) (obj j)).hom ≫ mul j i k q = mul i j k p

namespace Phases
variable (A : Phases C G)

def eval (i j : G) (p : i+j=0) := A.mul i j 0 p ≫ A.one.inv

def Onto : Prop :=
  ∀ i j (p : i+j=0), Epi (A.eval i j p) ∧ ∀ T, Epi (T ◁ A.eval i j p)

theorem contract (i j : G) (p : i+j=0) (q : j+i=0) :
    contracts (A.eval i j p) (A.eval j i q) := by
  unfold contracts eval
  rw [← A.left,← A.right,comp_whiskerRight,whiskerLeft_comp]
  simp only [Category.assoc,← comp_whiskerRight_assoc,← whiskerLeft_comp_assoc,
    Iso.inv_hom_id,id_whiskerRight,whiskerLeft_id,Category.id_comp]
  exact A.assoc i j i 0 0 i p q (zero_add _) (add_zero _)

variable [Balanced C] (sur : A.Onto)
include sur

theorem eval_iso (i j : G) (p : i+j=0) : IsIso (A.eval i j p) := by
  have q : j+i=0 := (add_comm ..).trans p
  let _ := (sur i j p).1
  exact iso _ _ (A.contract i j p q) (A.contract j i q p) (sur i j p).2

def inverse (i : G) : A.obj i ⊗ A.obj (-i) ≅ 𝟙_ C :=
  @asIso _ _ _ _ _ (A.eval_iso sur i (-i) (add_neg_cancel _))

theorem pair (i j a : G) (p : i+j=a) (k : G) (q : j+k=0) (r : a+k=i) :
    IsIso ((A.mul i j a p ▷ A.obj k) ≫ A.mul a k i r) := by
  rw [A.assoc i j k a 0 i p q r (add_zero _)]
  let _ := A.eval_iso sur j k q
  have e : A.mul i 0 i (add_zero _) = (A.obj i ◁ A.one.inv) ≫ (ρ_ (A.obj i)).hom := by
    rw [← A.right,← Category.assoc,← whiskerLeft_comp,Iso.inv_hom_id,whiskerLeft_id,
      Category.id_comp]
  rw [e,← Category.assoc (A.obj i ◁ _),← whiskerLeft_comp]
  change IsIso (_ ≫ (A.obj i ◁ A.eval j k q) ≫ _)
  infer_instance

theorem epi_mul (i j a : G) (p : i+j=a) : Epi (A.mul i j a p) := by
  have q : a + -j = i := by rw [← p,add_neg_cancel_right]
  have t := A.pair sur a (-j) i q j (neg_add_cancel _) p
  exact epi_of_epi (A.mul a (-j) i q ▷ A.obj j) _

theorem mono_mul (i j a : G) (p : i+j=a) : Mono (A.mul i j a p) := by
  have q : a + -j = i := by rw [← p,add_neg_cancel_right]
  have t := A.pair sur i j a p (-j) (add_neg_cancel _) q
  constructor
  intro U f g h
  let d := A.inverse sur (-j)
  have e : f ▷ A.obj (-j) = g ▷ A.obj (-j) := by
    apply (cancel_mono ((A.mul i j a p ▷ A.obj (-j)) ≫ A.mul a (-j) i q)).mp
    rw [← Category.assoc,← comp_whiskerRight,h,comp_whiskerRight,Category.assoc]
  have z : f ▷ (A.obj (-j) ⊗ A.obj (- -j)) = g ▷ (A.obj (-j) ⊗ A.obj (- -j)) := by
    calc
      _ = (α_ U _ _).inv ≫ ((f ▷ A.obj (-j)) ▷ A.obj (- -j)) ≫
        (α_ (A.obj i ⊗ A.obj j) _ _).hom := by monoidal
      _ = _ := by rw [e];monoidal
  apply (cancel_epi (U ◁ d.hom ≫ (ρ_ U).hom)).mp
  rw [Category.assoc,Category.assoc,← rightUnitor_naturality,← rightUnitor_naturality,
    ← Category.assoc,← Category.assoc,whisker_exchange,whisker_exchange,z]

theorem strong (i j a : G) (p : i+j=a) : IsIso (A.mul i j a p) := by
  let _ := A.epi_mul sur i j a p
  let _ := A.mono_mul sur i j a p
  exact isIso_of_mono_of_epi _

theorem period (i : G) {n : ℕ} (p : n • i = 0) : Period (A.obj i) n := by
  refine ⟨fun k => A.obj (k • i), ?_, ?_, ?_⟩
  · simpa only [zero_smul] using Nonempty.intro A.one.symm
  · intro k
    let _ := A.strong sur _ _ _ (succ_nsmul i k).symm
    exact ⟨asIso (A.mul _ _ _ (succ_nsmul i k).symm)⟩
  · simpa only [p] using Nonempty.intro A.one.symm

#print axioms strong
#print axioms period
end Phases
end MonsterRoute.OppositeTensor
