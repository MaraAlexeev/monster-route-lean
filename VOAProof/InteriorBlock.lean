import DecodeReturn
import FiniteWindow
import BoundedPair

/-! A finite bilinear candidate for each missing component.
All choices precede the construction of a vertical twist. On each
output weight, only a finite list of return numerators is used. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g)}
    {j : Fin n} (D : Reader z b Z r j)

def sliceAt (s : Sample (g^i) n) (r : End ℂ s.carrier) (j : Fin n) (t : ℂ) :=
  (s.twist.weight t).comap (piece s r j).subtype

namespace Reader

def tests (t : ℂ) := (observe Z r j D.u).comp (sliceAt s r j t).subtype

theorem finite_tests (t : ℂ) : Nonempty (Window (D.tests t)) := by
  let f : sliceAt s r j t →ₗ[ℂ] s.twist.weight t :=
    LinearMap.codRestrict _ ((piece s r j).subtype.comp (sliceAt s r j t).subtype)
      (fun x => x.property)
  have inj : Function.Injective f := by
    intro x y h
    have a := congrArg (fun v : s.twist.weight t => v.val) h
    exact Subtype.ext (Subtype.ext a)
  let _ : FiniteDimensional ℂ (s.twist.weight t) := s.twist.finrank t
  let _ : FiniteDimensional ℂ (sliceAt s r j t) := FiniteDimensional.of_injective f inj
  apply finite_window
  intro x y h
  exact Subtype.ext ((Function.LeftInverse.injective D.left) h)

def window (t : ℂ) := Classical.choice (D.finite_tests t)

variable {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The source weight is h, and the acting state has degree m. -/
def block (c : ℕ) (low : ℝ) (R : Single B X A) (m : ℤ) (h : ℂ) (q : ℤ) :
    B →ₗ[ℂ] X →ₗ[ℂ] piece s r j :=
  let t := h+m-q/n-1
  let E := D.window t
  let L := (sliceAt s r j t).subtype.comp E.decode
  let f (k : ↥E.indices) := bounded W n (D.index*c) R D.u (D.degree+m)
    (bound n low h D.degree) (bound n low h m) k.val q
  LinearMap.mk₂ ℂ (fun v x => L (fun k => f k v x))
    (by intros; rw [← map_add]; apply congrArg L; funext k; simp)
    (by intros; rw [← map_smul]; apply congrArg L; funext k; simp)
    (by intros; rw [← map_add]; apply congrArg L; funext k; simp)
    (by intros; rw [← map_smul]; apply congrArg L; funext k; simp)

theorem block_grade (c : ℕ) (low : ℝ) (R : Single B X A) (m : ℤ) (h : ℂ) (q : ℤ)
    (v : B) (x : X) :
    (D.block c low R m h q v x).val ∈ s.twist.weight (h+m-q/n-1) := by
  let E := D.window (h+m-q/n-1)
  exact (E.decode (fun k => bounded W n (D.index*c) R D.u (D.degree+m)
    (bound n low h D.degree) (bound n low h m) k.val q v x)).property

theorem block_forced {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℕ) (pz : z^n = 1)
    (T : TwistedModule (z^c) n M) (low : ℝ) (below : ∀ t, T.weight t ≠ ⊥ → low ≤ t.re)
    (out : M →ₗ[ℂ] A) (take : M →ₗ[ℂ] piece s r j)
    (grade : ∀ t y, y ∈ T.weight t → (take y).val ∈ s.twist.weight t)
    (probe : ∀ k y, out (T.YM D.u k y) = observe Z r j D.u (take y) k)
    (R : Single B X A) (x : X) {h y} (hy : y ∈ T.weight h)
    (ret : ∀ w k, R k w x = out (T.YM w k y))
    {m v} (mv : v ∈ W.grading m) (q : ℤ) :
    D.block c low R m h q v x = take (T.YM v q y) := by
  have pc : (z^c)^n = 1 := by rw [pow_right_comm,pz,one_pow]
  have hu : D.u ∈ (z^c).twistedEigenspace n (D.index*c) := by
    rw [← Fractional.phase_eq,mem,power D.phase,pow_mul,D.root]
  let t := h+m-q/n-1
  let E := D.window t
  let w : sliceAt s r j t := ⟨take (T.YM v q y),grade t _ (shifts T pos pc mv hy q)⟩
  change (sliceAt s r j t).subtype (E.decode (fun k =>
      bounded W n (D.index*c) R D.u (D.degree+m)
        (bound n low h D.degree) (bound n low h m) k.val q v x)) = (sliceAt s r j t).subtype w
  apply congrArg (sliceAt s r j t).subtype
  refine Eq.trans ?_ (E.left w)
  apply congrArg E.decode
  funext k
  rw [eval_bounded pos T out R x y ret hu v _ _ _ _ _ (product_stop D.hom mv)
    (weight_stop pos pc T below D.hom hy) (weight_stop pos pc T below mv hy),probe]
  rfl

end Reader
#print axioms Reader.block_forced
#print axioms Reader.block_grade
end MonsterRoute.PowerSectors.Desc
end
