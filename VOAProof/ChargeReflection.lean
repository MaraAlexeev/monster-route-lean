import CurrentReflection

/-! Reflection changes the sign of one charge, fixes the other,
and induces a conformal symmetry on the simultaneous zero-charge
highest space. This space need not have the ambient stress tensor. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

private theorem minus (h x : A) (i : ℤ) :
    W.smul (-h) i x = -W.smul h i x := by
  rw [← neg_one_smul ℂ h,W.smul_smul_left,neg_one_smul]

namespace Roots
variable (r : Roots W)
def Peak (a b : ℂ) (x : A) : Prop :=
  ∀ i : ℤ, 0 ≤ i →
    W.smul r.h i x = (if i = 0 then a else 0) • x ∧
    W.smul r.k i x = (if i = 0 then b else 0) • x

theorem peak_flip (a b : ℂ) (x : A) : r.Peak (-a) b (r.flip x) ↔ r.Peak a b x := by
  unfold Peak
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  have e : (if i = 0 then -a else 0) = -(if i = 0 then a else 0) := by split <;> simp
  have h : r.flip (W.smul r.h i x) = -W.smul r.h i (r.flip x) := by
    rw [r.flip.map_smul',r.flip_h,minus]
  have k : r.flip (W.smul r.k i x) = W.smul r.k i (r.flip x) := by
    rw [r.flip.map_smul',r.flip_k]
  have equ (u v : A) : r.flip u = r.flip v ↔ u = v := r.flip.toLinearEquiv.injective.eq_iff
  rw [e,neg_smul,← equ (W.smul r.h i x),← equ (W.smul r.k i x),h,k,map_smul,map_smul,
    neg_eq_iff_eq_neg]

end Roots

variable {C : Type} [AddCommGroup C] [Module ℂ C] {R : VertexOperatorAlgebra C}
  {r : Roots W}

structure Neutral (r : Roots W) (R : VertexOperatorAlgebra C) where
  put : C →ₗ[ℂ] A
  get : A →ₗ[ℂ] C
  left : ∀ u, get (put u) = u
  right : ∀ x, r.Peak 0 0 x → put (get x) = x
  neutral : ∀ u, r.Peak 0 0 (put u)
  vacuum : put R.vacuum = W.vacuum
  product : ∀ u i v, put (R.smul u i v) = W.smul (put u) i (put v)
  stress : ∃ a b : ℂ, put R.conformalVector = W.conformalVector -
    a • W.smul r.h (-1) r.h - b • W.smul r.k (-1) r.k

namespace Neutral
variable (D : Neutral r R)
def act := D.get.comp (r.flip.toLinearEquiv.toLinearMap.comp D.put)
theorem inj : Function.Injective D.put := Function.LeftInverse.injective D.left

theorem intertwine (x : C) : D.put (D.act x) = r.flip (D.put x) :=
  D.right _ (by simpa using (r.peak_flip 0 0 _).mpr (D.neutral x))

theorem onto : Function.Surjective D.act := by
  intro y
  obtain ⟨x,hx⟩ := r.flip.toLinearEquiv.surjective (D.put y)
  change r.flip x = _ at hx
  have h : r.Peak 0 0 x := (r.peak_flip 0 0 x).mp (by simpa [hx] using D.neutral y)
  exact ⟨D.get x,D.inj (by rw [D.intertwine,D.right x h,hx])⟩

def symmetry : Inclusion R R where
  f := D.act
  inj := fun x y e => D.inj (r.flip.toLinearEquiv.injective
    ((D.intertwine x).symm.trans ((congrArg D.put e).trans (D.intertwine y))))
  hom := ⟨D.inj (by rw [D.intertwine,D.vacuum,r.flip.map_vacuum]),fun u i v =>
    D.inj (by rw [D.intertwine,D.product,r.flip.map_smul',D.product,D.intertwine,D.intertwine])⟩
  conformal := by
    obtain ⟨a,b,h⟩ := D.stress
    apply D.inj
    rw [D.intertwine,h,map_sub,map_sub,map_smul,map_smul,r.flip.map_omega,
      r.flip.map_smul',r.flip.map_smul',r.flip_h,r.flip_k,minus]
    rw [← neg_one_smul ℂ r.h,W.smul_smul_right,neg_one_smul,neg_neg]

end Neutral
#print axioms Roots.peak_flip
#print axioms Neutral.symmetry
end MonsterRoute.Reflection
