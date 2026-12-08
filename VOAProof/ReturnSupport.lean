import TensorReturns
import InducedFields
import OrbitPhase

/-! Read the twisting character from just one live coefficient
of each prescribed return. All interior shifts follow from the
lowest weights. There is no scalar comparison assumption here. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
open VOA Channels
universe v u w
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type w} [AddCommGroup G] {A : Phases C G}

private theorem detected {B P Z : LWModule W} (I : Channels.Arrow B P Z) {n : ℂ}
    {x : B.carrier} {y : P.carrier} (h : I.val n x y ≠ 0) :
    phase (B.h+P.h-Z.h) = phase n := by
  symm
  apply (phase_eq ..).mpr
  by_contra no
  exact h (weight_coset I.property n no x y)

namespace Returns
variable (T : Returns A) (a : A.Onto) (R : Realization W C) (b : HasInverse (T.obj 0))

include a b in
theorem inverse (i : G) : HasInverse (T.obj i) := by
  obtain ⟨Y,⟨j⟩⟩ := b
  exact ⟨_,⟨whiskerRightIso (T.fromZero a i).symm _ ≪≫ inverseProduct (A.inverse a i) j⟩⟩

def row (i : G) := R.model (T.obj i) (T.inverse a b i)

def prescribed (i j : G) (p : i+j=0) :
    Channels.Arrow (A.row a R i) (T.row a R b j) (T.row a R b 0) :=
  R.read (A.invertible a i) (T.inverse a b j) (T.inverse a b 0) (T.back i j p).hom

structure Charges where
  value : G → ℂ
  zero : value 0 = 1
  add : ∀ i j, value (i+j) = value i * value j
  sample : ∀ i j (p : i+j=0), ∃ n x y, phase n = value i ∧ (T.prescribed a R b i j p).val n x y ≠ 0

variable (H : T.Charges a R b)

theorem old_integral (i j k : G) (p : i+j=k) :
    phase ((A.row a R i).h+(A.row a R j).h-(A.row a R k).h) = 1 := by
  let Y := A.field a R i j k p
  have ne : Y.val ≠ 0 := fun e => A.field_ne a R i j k p (Subtype.ext e)
  obtain ⟨m,t⟩ := common_coset Y.property (A.on_int a R i j k p 0) ne
  exact (phase_integral _).mpr ⟨-m,by rw [t];push_cast;ring⟩

include H

theorem return_phase (i j : G) (p : i+j=0) :
    phase ((A.row a R i).h+(T.row a R b j).h-(T.row a R b 0).h) = H.value i := by
  obtain ⟨_,_,_,e,h⟩ := H.sample i j p
  exact (detected _ h).trans e

theorem interior_phase (i j k : G) (p : i+j=k) :
    phase ((A.row a R i).h+(T.row a R b j).h-(T.row a R b k).h) = H.value i := by
  have w : i + -k = -j := by rw [← p];abel
  have nz : H.value (-k) ≠ 0 := by
    rw [← T.return_phase a R b H _ _ (neg_add_cancel k)]
    exact Complex.exp_ne_zero _
  apply mul_right_cancel₀ nz
  rw [← H.add,w,← T.return_phase a R b H _ _ (neg_add_cancel j),
    ← T.return_phase a R b H _ _ (neg_add_cancel k),← phase_add]
  rw [show (A.row a R i).h+(T.row a R b j).h-(T.row a R b k).h+
      ((A.row a R (-k)).h+(T.row a R b k).h-(T.row a R b 0).h) =
      ((A.row a R i).h+(A.row a R (-k)).h-(A.row a R (-j)).h)+
      ((A.row a R (-j)).h+(T.row a R b j).h-(T.row a R b 0).h) by ring,
      phase_add,old_integral a R i (-k) (-j) w,one_mul]

def orbit : Orbit A a R where
  obj := T.obj
  unitLike := T.inverse a b
  move := T.move a
  left := by
    intro i
    rw [T.left]
    change (A.one.hom ▷ T.obj i) ≫ (A.one.inv ▷ T.obj i) ≫ (λ_ _).hom = _
    rw [← Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.id_comp]
  assoc := T.assoc a
  char := H.value
  first := H.zero
  add := H.add
  off := by
    intro i j k p n ne x y
    by_contra h
    exact ne ((detected _ h).symm.trans (T.interior_phase a R b H i j k p))

theorem exact_op (i j : G) (p : i+j=0) :
    (T.orbit a R b H).op i j 0 p = T.prescribed a R b i j p := by
  change R.read _ _ _ (T.move a i j 0 p).hom = _
  rw [T.exact_return]
  rfl

#print axioms interior_phase
#print axioms exact_op
end Returns
end MonsterRoute.OppositeTensor.Phases
