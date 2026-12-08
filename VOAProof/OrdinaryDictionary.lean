import SimpleLoops
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import OrdinaryObjects
import GroundFromUnit
import OrdinaryChange
import UngradedInput

/-! In a complex linear tensor category, finite-dimensional endomorphism
spaces of simples give the required scalar dictionary canonically. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor
universe v u
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (one : Simple (𝟙_ C)) (small : ∀ X : C, Simple X → FiniteDimensional ℂ (X ⟶ X))

private def scalarHom : ℂ →* End (𝟙_ C) where
  toFun c := c • 𝟙 (𝟙_ C)
  map_one' := one_smul _ _
  map_mul' c d := by
    change (c*d) • 𝟙 (𝟙_ C) = (d • 𝟙 _) ≫ (c • 𝟙 _)
    rw [Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul,mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include one small in
private theorem bij : Function.Bijective (scalarHom (C:=C)) := by
  let _ := small _ one
  exact ⟨smul_left_injective ℂ (id_nonzero _),fun f => endomorphism_simple_eq_smul_id ℂ f⟩

def scalarEquiv := MulEquiv.ofBijective (scalarHom (C:=C)) (bij one small)

theorem scalar_action (s : End (𝟙_ C)) (X : C) :
    act s X = (scalarEquiv one small).symm s • 𝟙 X := by
  obtain ⟨c,rfl⟩ := (scalarEquiv one small).surjective s
  rw [MulEquiv.symm_apply_apply]
  change (λ_ X).inv ≫ ((c • 𝟙 (𝟙_ C)) ▷ X) ≫ (λ_ X).hom = _
  rw [MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,Category.id_comp,
    Linear.comp_smul,Iso.inv_hom_id]

def linearScalars : SimpleScalars C where
  value := (scalarEquiv one small).symm.toMonoidHom
  inj := (scalarEquiv one small).symm.injective
  scalar X x := by
    let _ := small X x
    simp only [scalar_action one small]
    refine ⟨fun _ _ h => (scalarEquiv one small).symm.injective
      (smul_left_injective ℂ (id_nonzero _) h),?_⟩
    intro f
    obtain ⟨c,t⟩ := endomorphism_simple_eq_smul_id ℂ f
    exact ⟨scalarEquiv one small c,by dsimp only;rw [MulEquiv.symm_apply_apply,t]⟩

#print axioms linearScalars
end MonsterRoute.OppositeTensor
end

/-! Full faithfulness on ordinary modules transports isomorphisms and
detects the unit by a single translation-annihilated vector. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Canonical Canonical.ZhuTest
universe v u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
    {F : Image W C} {X Y : Ordinary W}

def ofLW (M : LWModule W) : Ordinary W := { V := M.carrier, act := M.isMod }

def Full (F : Image W C) : Prop :=
  ∀ X Y : Ordinary W, Function.Bijective (F.send (X:=X) (Y:=Y))

namespace Full
variable (h : Full F)

def back (f : F.obj X ⟶ F.obj Y) : Map X Y := ((h X Y).2 f).choose

theorem sent (f : F.obj X ⟶ F.obj Y) : F.send (h.back f) = f := ((h X Y).2 f).choose_spec

theorem left (e : F.obj X ≅ F.obj Y) : Function.LeftInverse (h.back e.inv).f (h.back e.hom).f := by
  have t : (h.back e.hom).thenMap (h.back e.inv) = ident X := (h _ _).1 (by
    rw [F.comp,h.sent,h.sent,F.id,Iso.hom_inv_id])
  exact fun x => congrArg (fun f => f.f x) t

def equiv (e : F.obj X ≅ F.obj Y) : X.V ≃ₗ[ℂ] Y.V :=
  LinearEquiv.ofBijective (h.back e.hom).f ⟨(h.left e).injective,(h.left e.symm).surjective⟩

include h in
theorem vacuum_iff (s : W.IsSimple) (M : LWModule W) (ir : M.IsIrreducibleLW) :
    HasVacuum M ↔ Nonempty (F.obj (ofLW M) ≅ 𝟙_ C) := by
  constructor
  · rintro ⟨x,nx,d⟩
    let T := M.isMod.toWeakModule
    let f := ModuleVacuum.create T x
    have t : Intertwines T f := ModuleVacuum.intertwines (T:=T) d
    have nz : LinearMap.range f ≠ ⊥ := fun z =>
      nx (z.le ⟨W.vacuum,(T.act_vacuum (-1) x).trans (by simp)⟩)
    have onto : LinearMap.range f = ⊤ := (ir.2 t.image).resolve_left nz
    let e := LinearEquiv.ofBijective f ⟨t.injective s nz,LinearMap.range_eq_top.mp onto⟩
    let a : Map (vacuum W) (ofLW M) := ⟨f,t⟩
    let b : Map (ofLW M) (vacuum W) := ⟨e.symm.toLinearMap,by
      intro u k y
      apply e.injective
      change e (e.symm (T.act u k y)) = f (W.smul u k (e.symm y))
      rw [e.apply_symm_apply,t]
      exact congrArg (T.act u k) (e.apply_symm_apply y).symm⟩
    exact ⟨(F.unit ≪≫ F.iso a b e.symm_apply_apply e.apply_symm_apply).symm⟩
  · rintro ⟨u⟩
    let e := F.unit.symm ≪≫ u.symm
    let f := h.back e.hom
    refine ⟨f.f W.vacuum,fun t => s.vacuum_ne_zero ((h.left e).injective (t.trans (map_zero _).symm)),?_⟩
    have t := f.act W.conformalVector 0 W.vacuum
    exact t.symm.trans ((congrArg f.f (W.smul_vacuum_zero _)).trans (map_zero _))

#print axioms vacuum_iff
end Full
end MonsterRoute.OppositeTensor.Ordinary
end

/-! One correspondence for simple ordinary modules with their given
carriers. No choice on invertibles or coherence between choices is
required. The categorical comparison is tested on honest products and
iterates on a positive real interval. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Channels
universe v u
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C] {F : Image W C}

def Rep (F : Image W C) (X : C) (M : LWModule W) : Prop :=
  M.IsIrreducibleLW ∧ Nonempty (F.obj (ofLW M) ≅ X)

def Rep.iso {X M} (h : Rep F X M) := Classical.choice h.2

structure Dictionary (F : Image W C) where
  one : Simple (𝟙_ C)
  small : ∀ X : C, Simple X → FiniteDimensional ℂ (X ⟶ X)
  full : Full F
  simple : ∀ M : LWModule W, M.IsIrreducibleLW → Simple (F.obj (ofLW M))
  all : ∀ X, Simple X → ∃ M, Rep F X M
  read : ∀ {A B P : LWModule W}, A.IsIrreducibleLW → B.IsIrreducibleLW → P.IsIrreducibleLW →
    (F.obj (ofLW A) ⊗ F.obj (ofLW B) ⟶ F.obj (ofLW P)) ≃ Channels.Arrow A B P
  value : ∀ {A B P : LWModule W} (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (p : P.IsIrreducibleLW) f n u v, (read a b p f).val n u v = F.coefficient f n 0 u v
  scales : ∀ {X Y Z} (f : F.obj X ⊗ F.obj Y ⟶ F.obj Z) (c : ℂ) n u v,
    F.coefficient (c • f) n 0 u v = c • F.coefficient f n 0 u v
  vacuum : ∀ X (k : ℤ) u x,
    F.coefficient ((F.unit.inv ▷ F.obj X) ≫ (λ_ _).hom) k 0 u x = X.act.act u k x
  exchange : ∀ {A B P : LWModule W} (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW)
    (p : P.IsIrreducibleLW) f, Exchanged (A:=A) (B:=B) (P:=P)
      (read a b p f).val (read b a p ((β_ _ _).hom ≫ f)).val
  associate : ∀ {A B X Y P Z : LWModule W}
    (a : A.IsIrreducibleLW) (b : B.IsIrreducibleLW) (x : X.IsIrreducibleLW)
    (y : Y.IsIrreducibleLW) (p : P.IsIrreducibleLW) (z : Z.IsIrreducibleLW)
    (i : F.obj (ofLW A) ⊗ F.obj (ofLW B) ⟶ F.obj (ofLW P))
    (j : F.obj (ofLW P) ⊗ F.obj (ofLW X) ⟶ F.obj (ofLW Y))
    (k : F.obj (ofLW B) ⊗ F.obj (ofLW X) ⟶ F.obj (ofLW Z))
    (l : F.obj (ofLW A) ⊗ F.obj (ofLW Z) ⟶ F.obj (ofLW Y)),
    (i ▷ _) ≫ j = (α_ _ _ _).hom ≫ (_ ◁ k) ≫ l →
    Channels.Arrow.Associates (read a b p i) (read p x y j) (read b x z k) (read a z y l)

namespace Dictionary
variable (T : Dictionary F)
    {A B P X Y Z : C} {M N L U V G : LWModule W}
    (a : Rep F A M) (b : Rep F B N) (p : Rep F P L)
    (x : Rep F X U) (y : Rep F Y V) (z : Rep F Z G)

def arrow : (A ⊗ B ⟶ P) ≃ Channels.Arrow M N L :=
  (pull a.iso b.iso p.iso).trans (T.read a.1 b.1 p.1)

theorem at_mode (f : A ⊗ B ⟶ P) n u v :
    (T.arrow a b p f).val n u v = F.coefficient (pull a.iso b.iso p.iso f) n 0 u v :=
  T.value _ _ _ _ _ _ _

theorem zero : T.arrow a b p 0 = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [T.at_mode]
  change F.coefficient ((a.iso.hom ⊗ₘ b.iso.hom) ≫ 0 ≫ p.iso.inv) n 0 u v = 0
  rw [Limits.zero_comp,Limits.comp_zero,F.zero]

theorem braid (f : A ⊗ B ⟶ P) : Exchanged (A:=M) (B:=N) (P:=L)
    (T.arrow a b p f).val (T.arrow b a p ((β_ B A).hom ≫ f)).val := by
  simp only [arrow,Equiv.trans_apply,pull_braid]
  exact T.exchange _ _ _ _

theorem assoc (i : A ⊗ B ⟶ P) (j : P ⊗ X ⟶ Y) (k : B ⊗ X ⟶ Z) (l : A ⊗ Z ⟶ Y)
    (h : (i ▷ X) ≫ j = (α_ A B X).hom ≫ (A ◁ k) ≫ l) :
    Channels.Arrow.Associates (T.arrow a b p i) (T.arrow p x y j) (T.arrow b x z k)
      (T.arrow a z y l) :=
  T.associate _ _ _ _ _ _ _ _ _ _ (pull_assoc a.iso b.iso p.iso x.iso y.iso z.iso _ _ _ _ h)

#print axioms assoc
end Dictionary
end MonsterRoute.OppositeTensor.Ordinary
end

/-! A single ordinary correspondence yields all models and comparisons
used in induction. Changes of representative require no scalar choices. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary.Dictionary
open VOA Channels
universe v u
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C] {F : Image W C} (T : Dictionary F)

def model (X : C) (x : HasInverse X) := (T.all X (simple_inverse T.one x)).choose
theorem rep (X : C) (x : HasInverse X) : Rep F X (T.model X x) :=
  (T.all X (simple_inverse T.one x)).choose_spec

def realization : Realization W C where
  model := T.model
  simple X x := (T.rep X x).1
  read a b p := T.arrow (T.rep _ a) (T.rep _ b) (T.rep _ p)
  live := by
    intro A B P a b p m iso h
    have e : m = 0 := (T.arrow (T.rep _ a) (T.rep _ b) (T.rep _ p)).injective
      (h.trans (T.zero _ _ _).symm)
    let _ := simple_inverse T.one p
    exact id_nonzero P ((IsIso.inv_hom_id m).symm.trans
      ((congrArg (fun f => inv m ≫ f) e).trans Limits.comp_zero))
  exchange := fun _ _ _ _ => T.braid _ _ _ _
  associate := fun _ _ _ _ _ _ _ _ _ _ h => T.assoc _ _ _ _ _ _ _ _ _ _ h

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem scale {A B P : C} {M N L : LWModule W} (a : Rep F A M) (b : Rep F B N)
    (p : Rep F P L) (f : A ⊗ B ⟶ P) (s : End (𝟙_ C)) n u v :
    (T.arrow a b p (OppositeTensor.act s _ ≫ f)).val n u v =
      (linearScalars T.one T.small).value s • (T.arrow a b p f).val n u v := by
  rw [T.at_mode,T.at_mode,scalar_action T.one T.small,Linear.smul_comp,Category.id_comp]
  change F.coefficient ((a.iso.hom ⊗ₘ b.iso.hom) ≫ ((scalarEquiv T.one T.small).symm s • f) ≫ p.iso.inv) n 0 u v = _
  rw [Linear.smul_comp,Linear.comp_smul,T.scales]
  rfl

def scalars : Scalars T.realization where
  value := (linearScalars T.one T.small).value
  scales a b p := T.scale (T.rep _ a) (T.rep _ b) (T.rep _ p)

def comparison (s : W.IsSimple) : OrdinaryComparison T.realization (linearScalars T.one T.small) where
  one := T.one
  rep := Rep F
  simple := by
    intro X M h
    let _ := T.simple M h.1
    exact ⟨Simple.of_iso h.iso.symm,h.1⟩
  cover M ir := ⟨_,ir,⟨Iso.refl _⟩⟩
  model := T.all
  vacuum := by
    intro X M x
    rw [T.full.vacuum_iff s M x.1]
    exact ⟨fun ⟨i⟩ => ⟨x.iso.symm ≪≫ i⟩,fun ⟨i⟩ => ⟨x.iso ≪≫ i⟩⟩
  read a x y := T.arrow (T.rep _ a) x y
  zero a x y := T.zero (T.rep _ a) x y
  onto a x y := (T.arrow (T.rep _ a) x y).surjective
  scales a x y := T.scale (T.rep _ a) x y
  exchange := by
    intro A X Y M N a x y f
    refine ⟨T.arrow x (T.rep _ a) y ((β_ X A).hom ≫ f),T.braid _ _ _ _,?_⟩
    rw [loop,Category.assoc]
    exact T.braid _ _ _ _
  associate a b x y p z := T.assoc (T.rep _ a) (T.rep _ b) (T.rep _ p) x y z

#print axioms comparison
end MonsterRoute.OppositeTensor.Ordinary.Dictionary
end

/-! Full faithfulness and the usual left unit action identify every
chosen model, including its normalization at an embedded vacuum. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary.Dictionary
open VOA
universe v u
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
    [Linear ℂ C] {F : Image W C} (T : Dictionary F) {X Y Z : Ordinary W}

def equiv (X : Ordinary W) (x : HasInverse (F.obj X)) :=
  T.full.equiv (T.rep _ x).iso

theorem modes (x : HasInverse (F.obj X)) (y : HasInverse (F.obj Y)) (z : HasInverse (F.obj Z))
    (f : F.obj X ⊗ F.obj Y ⟶ F.obj Z) n u v :
    T.equiv Z z ((T.arrow (T.rep _ x) (T.rep _ y) (T.rep _ z) f).val n u v) =
      F.coefficient f n 0 (T.equiv X x u) (T.equiv Y y v) := by
  rw [T.at_mode]
  have h := F.output (pull (T.rep _ x).iso (T.rep _ y).iso (T.rep _ z).iso f)
    (T.full.back (T.rep _ z).iso.hom) n 0 u v
  rw [T.full.sent,pull_post] at h
  have k := F.inputs (T.full.back (T.rep _ x).iso.hom) (T.full.back (T.rep _ y).iso.hom) f n 0 u v
  rw [T.full.sent,T.full.sent] at k
  exact h.symm.trans k

omit [BraidedCategory C] [Abelian C] [Linear ℂ C] in
private theorem unit_square {A A' B B' U : C} (i : A' ≅ A) (j : B' ≅ B)
    (q : 𝟙_ C ≅ A) (p : U ⟶ 𝟙_ C) (b : U ⟶ A') (h : b ≫ i.hom = p ≫ q.hom) :
    (b ⊗ₘ 𝟙 _) ≫ pull i j j ((q.inv ▷ B) ≫ (λ_ B).hom) =
      (p ▷ B') ≫ (λ_ B').hom := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc,pull_post]
  rw [tensorHom_comp_tensorHom_assoc,h,Category.id_comp,← tensorHom_id,
    tensorHom_comp_tensorHom_assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.comp_id,
    ← leftUnitor_naturality,← tensorHom_id,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    Category.comp_id,Category.id_comp]

theorem base (x : HasInverse (F.obj X)) (j : Map (Ordinary.vacuum W) X) (q : 𝟙_ C ≅ F.obj X)
    (h : q.hom = F.unit.hom ≫ F.send j) {Y : C} {M : LWModule W} (y : Rep F Y M)
    (u : D) (n : ℤ) v :
    (T.arrow (T.rep _ x) y y ((q.inv ▷ Y) ≫ (λ_ Y).hom)).val n ((T.equiv X x).symm (j.f u)) v =
      M.isMod.act u n v := by
  let i := (T.rep _ x).iso
  let b := j.thenMap (T.full.back i.inv)
  have e : F.send b ≫ i.hom = F.unit.inv ≫ q.hom := by
    simp only [b,F.comp,T.full.sent,Category.assoc,Iso.inv_hom_id,Category.comp_id,h,
      Iso.inv_hom_id_assoc]
  have t : b.f u = (T.equiv X x).symm (j.f u) := by
    apply (T.equiv X x).injective
    rw [LinearEquiv.apply_symm_apply]
    exact T.full.left i.symm (j.f u)
  rw [T.at_mode,← t]
  have k := F.inputs b (ident (ofLW M))
    (pull i y.iso y.iso ((q.inv ▷ Y) ≫ (λ_ Y).hom)) n 0 u v
  rw [F.id,unit_square i y.iso q F.unit.inv _ e,T.vacuum] at k
  exact k.symm

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

def models (s : W.IsSimple) : F.Models (T.comparison s) where
  equiv := T.equiv
  read x y z f n := T.modes x y z f n
  left x j q h := fun y => T.base x j q h (T.rep _ y)
  ordinary x j q h := fun y => T.base x j q h y

#print axioms models
end MonsterRoute.OppositeTensor.Ordinary.Dictionary

namespace MonsterRoute.Canonical.Quartic
open VOA OppositeTensor

def TensorTheory {D : Type} [AddCommGroup D] [Module ℂ D] (W : VertexOperatorAlgebra D) : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C)
    (_b : BraidedCategory C) (_ab : Abelian C) (_l : Linear ℂ C)
    (_p : MonoidalPreadditive C) (_t : MonoidalLinear ℂ C)
    (F : Ordinary.Image W C), Nonempty (Ordinary.Dictionary F) ∧ ExtensionLaw F

theorem ungraded_of_tensor {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    (s : W.IsSimple) (h : TensorTheory W) : UngradedInput W := by
  obtain ⟨C,c,m,b,ab,l,p,t,F,⟨T⟩,extension⟩ := h
  exact ⟨C,c,m,b,inferInstance,ab,T.realization,linearScalars T.one T.small,T.comparison s,
    T.scalars,F,rfl,T.rep,⟨T.models s⟩,extension⟩

#print axioms ungraded_of_tensor
end MonsterRoute.Canonical.Quartic
end
