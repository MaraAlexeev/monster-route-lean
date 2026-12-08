import GluedVOA
import FrickeExtension

/-! The summands needed from projective fields, stated before an ambient
VOA has been built. The neutral fields do not change during gluing. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]
open VOA.VertexOperatorAlgebra Reflection Fractional Canonical Products
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {B : Type} [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra B}
  {g : Aut V} {s : Sample g (orderOf g)} {D : Fields G A} {C : Conformal D}
local notation "Y₀" => (fun (x : A) (m : ℤ) => mode (D.Y x) m)

def rawPeak (D : Fields G A) (h k : A) (p q : ℂ) (x : A) : Prop :=
  ∀ i : ℤ, 0 ≤ i →
    mode (D.Y h) i x = (if i = 0 then p else 0) • x ∧
    mode (D.Y k) i x = (if i = 0 then q else 0) • x

structure Summands (C : Conformal D) (s : Sample g (orderOf g)) where
  h : C.grading 1
  k : C.grading 1
  h0 : D.proj 0 h = h
  k0 : D.proj 0 k = k
  commute : Y₀ h 0 k = 0
  cross : Y₀ h 1 k = 0
  hh : Y₀ h 1 h ≠ 0
  kk : Y₀ k 1 k ≠ 0
  put : (orbifold (Subgroup.zpowers g)).carrier →ₗ[ℂ] A
  inj : Function.Injective put
  neutral : ∀ x, D.proj 0 (put x) = put x
  image : ∀ x, rawPeak D h k 0 0 x ↔ x ∈ LinearMap.range put
  unit : put (fixedTheory g).vacuum = C.vac
  action : ∀ x i y, put ((fixedTheory g).smul x i y) = Y₀ (put x) i (put y)
  stress : ∃ b : ℂ, put (fixedTheory g).conformalVector = C.ω -
    (1/(4*(orderOf g:ℂ))) • Y₀ h (-1) h - b • Y₀ k (-1) k
  a : ℂ
  primitive : IsPrimitiveRoot a (orderOf g)
  m : ℂ
  ordinary : B →ₗ[ℂ] A
  faithful : ∀ x ∈ part g a, ordinary x = 0 → x = 0
  onto : ∀ v, rawPeak D h k (-1) m v → ∃ y ∈ part g a, ordinary y = v
  ordinary_action : ∀ u i y, y ∈ part g a →
    ordinary (V.smul ((forgetFixed g).f u) i y) = Y₀ (put u) i (ordinary y)
  twisted : s.carrier →ₗ[ℂ] A
  peak : ∀ x ∈ integral s.twist, rawPeak D h k 1 m (twisted x)
  faithful_twist : ∀ x ∈ integral s.twist, twisted x = 0 → x = 0
  twisted_action : ∀ u i x, x ∈ integral s.twist →
    twisted (firstModes s.twist u i x) = Y₀ (put u) i (twisted x)
  ground : s.carrier →ₗ[ℂ] A
  charge : rawPeak D h k 2 0 (ground s.x)
  energy : ground (s.twist.YM V.conformalVector (orderOf g) s.x) =
    Y₀ (put (fixedTheory g).conformalVector) 1 (ground s.x)
  opposite : C.grading 1
  minus : Y₀ h 0 opposite = (-2:ℂ) • opposite.val
  zero : Y₀ k 0 opposite = 0
  pair : Y₀ (ground s.x) 1 opposite ≠ 0
  homogeneous : ∃ i j, D.proj i (ground s.x) = ground s.x ∧ D.proj j opposite = opposite

namespace Summands
variable (T : Summands C s) (S : D.P.Solution)

theorem unchanged (x : A) (hx : D.proj 0 x = x) (i : ℤ) (y : A) :
    (C.build S).smul x i y = mode (D.Y x) i y := by
  change mode (D.corrected S x) i y = _
  rw [D.neutral S x hx]

theorem highest (a b : ℂ) (x : A) :
    HighestAt (W := C.build S) T.h T.k a b x ↔ rawPeak D T.h T.k a b x := by
  unfold HighestAt rawPeak
  simp only [unchanged S _ T.h0,unchanged S _ T.k0]

def core : Core (W := C.build S) T.h T.k (fixedTheory g) where
  put := T.put
  inj := T.inj
  image := fun x => (T.highest S _ _ x).trans (T.image x)
  vacuum := T.unit
  product := fun x i y => (T.action x i y).trans (unchanged S _ (T.neutral x) i _).symm
  stress := by
    obtain ⟨b,eq⟩ := T.stress
    refine ⟨1/(4*(orderOf g:ℂ)),b,?_⟩
    rw [unchanged S _ T.h0,unchanged S _ T.k0]
    exact eq

def copies : Copies (T.core S) s T.a where
  charge := T.m
  ordinary := T.ordinary
  faithful := T.faithful
  onto := fun x hx => T.onto _ ((T.highest S _ _ x).mp hx)
  action := fun u i y hy => (T.ordinary_action u i y hy).trans
    (unchanged S _ (T.neutral u) i _).symm
  twisted := T.twisted
  peak := fun x hx => (T.highest S _ _ _).mpr (T.peak x hx)
  inj := T.faithful_twist
  fields := fun u i x hx => (T.twisted_action u i x hx).trans
    (unchanged S _ (T.neutral u) i _).symm

end Summands
#print axioms Summands.core
#print axioms Summands.copies
end MonsterRoute.Gluing
