import SimpleInduction
import OrdinaryTensor
import SimpleShift
import OrdinaryProduct
import SourcePhases

/-! Read on the given ordinary modules. In particular, there is
no implicit change of representatives at the source or the unit. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary.Correspondence
open VOA
universe v u
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6144
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [Linear ℂ C] (T : Correspondence W C)
    {A B P Q : LWModule W}

abbrev atObj (M : LWModule W) := T.obj (ofLW M)

def atField (f : T.atObj A ⊗ T.atObj B ⟶ T.atObj P) : Channels.Arrow A B P :=
  T.read (A:=ofLW A) (B:=ofLW B) (P:=ofLW P) f

theorem atZero : T.atField (A:=A) (B:=B) (P:=P) 0 = 0 := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact T.image.zero (ofLW A) (ofLW B) (ofLW P) n 0 x y

theorem atLive (p : P.IsIrreducibleLW) (f : T.atObj A ⊗ T.atObj B ⟶ T.atObj P)
    (live : IsIso f) : T.atField f ≠ 0 := by
  let _ := T.simple P p
  intro h
  have z : f = 0 := (T.read (A:=ofLW A) (B:=ofLW B) (P:=ofLW P)).injective
    (h.trans (T.atZero (A:=A) (B:=B) (P:=P)).symm)
  apply id_nonzero (T.atObj P)
  exact (IsIso.inv_hom_id f).symm.trans
    ((congrArg (fun u => inv f ≫ u) z).trans Limits.comp_zero)

theorem only_target (p : P.IsIrreducibleLW) (q : Q.IsIrreducibleLW)
    (m : T.atObj A ⊗ T.atObj B ⟶ T.atObj P) (live : IsIso m)
    (I : Channels.Arrow A B Q) (ne : I ≠ 0) : LWModule.Iso W Q P := by
  let _ := T.simple P p
  let _ := T.simple Q q
  obtain ⟨f,h⟩ := (T.read (A:=ofLW A) (B:=ofLW B) (P:=ofLW Q)).surjective I
  have nz : inv m ≫ f ≠ 0 := by
    intro z
    have eq : f = 0 := by
      simpa only [← Category.assoc,IsIso.hom_inv_id,Category.id_comp,Limits.comp_zero] using
        congrArg (fun t => m ≫ t) z
    subst f
    exact ne (h.symm.trans (T.atZero (A:=A) (B:=B) (P:=Q)))
  let _ := epi_of_nonzero_to_simple nz
  let _ := isIso_of_epi_of_nonzero nz
  let e : T.image.obj (ofLW Q) ≅ T.image.obj (ofLW P) := (asIso (inv m ≫ f)).symm
  have full : Full T.image := T.full
  exact ⟨⟨full.equiv e,(full.back e.hom).act⟩⟩

theorem unit_read (b : Map (vacuum W) (ofLW A))
    (m : T.atObj A ⊗ T.atObj B ⟶ T.atObj B)
    (h : ((T.unit.hom ≫ T.send b) ▷ T.atObj B) ≫ m = (λ_ _).hom)
    (u : D) (k : ℤ) (x : B.carrier) :
    (T.atField m).val k (b.f u) x = B.isMod.act u k x := by
  have e : (T.send b ⊗ₘ T.send (ident (ofLW B))) ≫ m =
      (T.unit.inv ▷ T.obj (ofLW B)) ≫ (λ_ _).hom := by
    rw [T.id,tensorHom_id,← h,← Category.assoc,← comp_whiskerRight,
      ← Category.assoc,T.unit.inv_hom_id,Category.id_comp]
  have y := T.inputs b (ident (ofLW B)) m k u x
  rw [e,T.action] at y
  exact y.symm.trans (moduleModes_apply_intCast B.isMod k u x)

theorem exchanged (m : T.atObj A ⊗ T.atObj B ⟶ T.atObj P) :
    Channels.Exchanged (A:=A) (B:=B) (P:=P)
      (T.atField m).val (T.atField ((β_ _ _).hom ≫ m)).val :=
  T.exchange m

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem off (m : T.atObj A ⊗ T.atObj B ⟶ T.atObj P) {z : ℂ}
    (h : (linearScalars T.one T.small).Pair (T.atObj A) (T.atObj B) z)
    (n : ℂ) (ne : Channels.phase n ≠ z) (x y) : (T.atField m).val n x y = 0 := by
  obtain ⟨s,rfl,eq⟩ := h
  have b := T.exchanged ((β_ _ _).hom ≫ m)
  rw [← Category.assoc,show (β_ _ _).hom ≫ (β_ _ _).hom = OppositeTensor.act s _ from eq,
    scalar_action T.one T.small,Linear.smul_comp,Category.id_comp] at b
  exact Channels.eigen_support (T.exchanged m) b (T.scale m _) n ne x y

#print axioms only_target
#print axioms off
end MonsterRoute.OppositeTensor.Ordinary.Correspondence
end

/-! Work directly on the eigenspaces in the good source. The two
definitions of their ordinary action agree by reduction. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Canonical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem choose_translates {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    (T : Correspondence W C) {G : Type} [AddCommGroup G] (P : Phases C G)
    (a : P.Onto) (B : LWModule W) (ir : B.IsIrreducibleLW) :
    ∃ M : G → LWModule W, M 0 = B ∧ (∀ j, (M j).IsIrreducibleLW) ∧
      Nonempty (∀ j, P.obj j ⊗ T.atObj B ≅ T.atObj (M j)) := by
  classical
  have h (j : G) : ∃ Y : LWModule W, (j = 0 → Y = B) ∧ Y.IsIrreducibleLW ∧
      Nonempty (P.obj j ⊗ T.atObj B ≅ T.atObj Y) := by
    by_cases z : j = 0
    · subst j
      exact ⟨B,fun _ => rfl,ir,⟨whiskerRightIso P.one.symm _ ≪≫ λ_ _⟩⟩
    obtain ⟨Y,s,⟨e⟩⟩ := T.all _ (simple_tensor (P.invertible a j) (T.simple B ir))
    exact ⟨Y,fun eq => (z eq).elim,s,⟨e.symm⟩⟩
  choose M e s t using h
  exact ⟨M,e 0 rfl,s,⟨fun j => (t j).some⟩⟩

variable {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    (hx : Good X) (ord : orderOf g = n) (T : Correspondence (fixedTheory g) C)

abbrev horizontal (hx : Good X) (ord : orderOf g = n) := SourcePhases.family hx.2.1.simple ord

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hx ord in
theorem presentation :
    ∃ L : Lift T.image (MonsterRoute.Reflection.original g), ∃ per : g^n=1, (L.pieces per).axis.Onto := by
  let I := MonsterRoute.Reflection.original g
  obtain ⟨alg,u,b,z⟩ := T.extensionLaw (whole I) X.V hx I.j (inclusion I) rfl (fun _ _ _ => rfl)
  let L : Lift T.image (MonsterRoute.Reflection.original g) := ⟨alg,u,b,z⟩
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  refine ⟨L,per,L.onto per T.one hx.2.1.simple ?_⟩
  intro i
  obtain ⟨x,m,k⟩ := SourcePhases.all_live hx.2.1.simple ord i
  exact fun eq => k (eq.le m)

variable (L : Lift T.image (MonsterRoute.Reflection.original g)) (per : g^n=1) (a : (L.pieces per).axis.Onto)

/-- The tensor construction and the spectral construction use the same carriers,
mode maps and grading. Even the identification of ordinary objects is definitional. -/
theorem piece_eq (i : ZMod n) :
    piece (MonsterRoute.Reflection.original g) i = ofLW (horizontal hx ord i) := rfl

def sourceField (i j k : ZMod n) (p : i+j=k) :
    Channels.Arrow (horizontal hx ord i) (horizontal hx ord j) (horizontal hx ord k) :=
  T.atField (A:=horizontal hx ord i) (B:=horizontal hx ord j) (P:=horizontal hx ord k)
    ((L.pieces per).axis.mul i j k p)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include a in
theorem only_next (j : ZMod n) (Y : LWModule (fixedTheory g)) (ir : Y.isMod.IsIrreducible)
    (q : Channels.Arrow (horizontal hx ord 1) (horizontal hx ord j) Y) (ne : q ≠ 0) :
    LWModule.Iso (fixedTheory g) Y (horizontal hx ord (j+1)) :=
  T.only_target (A:=horizontal hx ord 1) (B:=horizontal hx ord j) (P:=horizontal hx ord (j+1))
    (SourcePhases.simple hx.2.1.simple ord _) ir
    ((L.pieces per).axis.mul 1 j _ (add_comm ..)) ((L.pieces per).axis.strong a 1 j _ (add_comm ..)) q ne

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include T L per in
theorem source_skew (i j k : ZMod n) (p : i+j=k) (q : j+i=k) :
    Channels.Skew (A:=horizontal hx ord i) (B:=horizontal hx ord j) (P:=horizontal hx ord k)
      (sourceField hx ord T L per i j k p).val (sourceField hx ord T L per j i k q).val := by
  have h := T.exchanged (A:=horizontal hx ord i) (B:=horizontal hx ord j) (P:=horizontal hx ord k)
    ((L.pieces per).axis.mul i j k p)
  change Channels.Exchanged (A:=horizontal hx ord i) (B:=horizontal hx ord j) (P:=horizontal hx ord k)
    (sourceField hx ord T L per i j k p).val
    (T.atField (A:=horizontal hx ord j) (B:=horizontal hx ord i) (P:=horizontal hx ord k)
      ((β_ ((L.pieces per).axis.obj j) ((L.pieces per).axis.obj i)).hom ≫ (L.pieces per).axis.mul i j k p)).val at h
  rw [(L.pieces per).axis.comm j i k q p] at h
  exact h.skew

include a in
theorem source_integral (i j k : ZMod n) (p : i+j=k) :
    Channels.Arrow.On (sourceField hx ord T L per i j k p) 0 := by
  intro m no x y
  have ne : Channels.phase m ≠ 1 := by
    intro e
    exact no ((Channels.phase_eq ..).mp (by simpa [Channels.phase] using e))
  exact T.off (A:=horizontal hx ord i) (B:=horizontal hx ord j) (P:=horizontal hx ord k)
    ((L.pieces per).axis.mul i j k p)
    ((linearScalars T.one T.small).pair_one.mpr ((L.pieces per).axis.loop_self a i j)) m ne x y

#print axioms piece_eq
#print axioms presentation
#print axioms only_next
#print axioms source_integral
end MonsterRoute.OppositeTensor.Ordinary
end

/-! All source and action data needed for positivity and generator
existence are consequences of the ordinary tensor correspondence. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Canonical
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 12288
variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    (hx : Good X) (ord : orderOf g = n) (T : Correspondence (fixedTheory g) C)

variable (L : Lift T.image (MonsterRoute.Reflection.original g)) (per : g^n=1) (a : (L.pieces per).axis.Onto)

include T L per a in
theorem translates : SourcePhases.Actions hx ord := by
  intro B ir
  obtain ⟨M,z,s,⟨e⟩⟩ := choose_translates T (L.pieces per).axis a B ir
  obtain ⟨χ,o,plus,pair⟩ := (L.pieces per).axis.shift_character e a (linearScalars T.one T.small) (T.simple B ir)
  let op := fun i j k (p : i+j=k) =>
    T.atField (A:=horizontal hx ord i) (B:=M j) (P:=M k) ((L.pieces per).axis.shiftMap e i j k p)
  let split : Channels.Split (horizontal hx ord) X.A :=
    { put := fun j => (put (MonsterRoute.Reflection.original g) j).f
      get := fun j => (get (MonsterRoute.Reflection.original g) per j).f
      same := same (MonsterRoute.Reflection.original g) per
      off := off (MonsterRoute.Reflection.original g) per
      total := total (MonsterRoute.Reflection.original g) per }
  let b := base (MonsterRoute.Reflection.original g) n
  have prod (i j k) (p : i+j=k) (x : (horizontal hx ord i).carrier) (y : (horizontal hx ord j).carrier) (d : ℤ) :
      X.V.smul (split.put i x) d (split.put j y) =
        split.put k ((sourceField hx ord T L per i j k p).val d x y) :=
    (L.product per i j k p d x y).symm
  let F : SimpleOrbit (horizontal hx ord) X.V :=
    { split := split
      base := b.f
      vac := (MonsterRoute.Reflection.original g).j.hom.map_vacuum
      stress := (MonsterRoute.Reflection.original g).j.conformal
      field := sourceField hx ord T L per
      mul := prod
      source := SourcePhases.simple hx.2.1.simple ord
      skew := source_skew hx ord T L per
      integral := source_integral hx ord T L per a
      row := M
      simple := s
      op := op
      op_ne := fun i j k p => T.atLive (A:=horizontal hx ord i) (B:=M j) (s k) _
        ((L.pieces per).axis.shift_iso e a i j k p)
      unit_on := fun j => T.unit_read (A:=horizontal hx ord 0) (B:=M j) b _ ((L.pieces per).axis.shift_unit e j)
      op_assoc := fun i j k d b f p q r t =>
        (T.associate (A:=ofLW (horizontal hx ord i)) (B:=ofLW (horizontal hx ord j)) (X:=ofLW (M k))
          (Y:=ofLW (M f)) (P:=ofLW (horizontal hx ord d)) (Z:=ofLW (M b))
          ((L.pieces per).axis.mul i j d p) ((L.pieces per).axis.shiftMap e d k f r)
          ((L.pieces per).axis.shiftMap e j k b q) ((L.pieces per).axis.shiftMap e i b f t)).mp
            ((L.pieces per).axis.shift_assoc e i j k d b f p q r t)
      char := χ
      first := o
      add := plus
      op_zero := fun i j k p => T.off (A:=horizontal hx ord i) (B:=M j) (P:=M k)
        ((L.pieces per).axis.shiftMap e i j k p) (pair i j) }
  exact ⟨F,⟨fun _ x => x.property,fun _ => rfl⟩,z⟩

theorem from_ordinary (h : HasCorrespondence (fixedTheory g)) :
    SourcePhases.OnlyNext hx ord ∧ SourcePhases.Actions hx ord := by
  obtain ⟨C,c,m,b,ab,l,p,t,⟨T⟩⟩ := h
  obtain ⟨L,per,a⟩ := presentation hx ord T
  exact ⟨only_next hx ord T L per a,translates hx ord T L per a⟩

#print axioms translates
#print axioms from_ordinary
end MonsterRoute.OppositeTensor.Ordinary
end
