import HalfFields
import ProjectiveFields

/-! Normalize the integral acting line and the fractional column
compatibly. The only extra scalar law is the pentagon with the last
entry on the column. No cochain on the whole label group is needed. -/
noncomputable section
namespace MonsterRoute.Fractional.Column
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1000000
variable {G : Type} [AddCommGroup G]

structure Extension (P : Gluing.Cocycle G Gluing.Phase) where
  F : G → G → G → Gluing.Phase
  zero : ∀ j k, F 0 j k = 0
  pent : ∀ i j k l, P.F i j k + F i (j+k) l + F j k l = F (i+j) k l + F i j (k+l)

namespace Extension
variable {P : Gluing.Cocycle G Gluing.Phase} (E : Extension P) (S : P.Solution)

/-- The residual associator after rescaling products on the line. -/
def residual : Factor G where
  f i j k := (E.F i j k - S.c i j).toMul
  zero := fun j k => by rw [E.zero,S.first,sub_zero]; rfl
  assoc := by
    intro i j k l
    change ((E.F j k l - S.c j k) + (E.F i (j+k) l - S.c i (j+k))).toMul =
      ((E.F i j (k+l) - S.c i j) + (E.F (i+j) k l - S.c (i+j) k)).toMul
    congr 1
    linear_combination (norm := abel) E.pent i j k l + S.assoc i j k

theorem first (i j k) : (E.residual S).inv i j k =
    Gluing.scalar (S.c i j) * Gluing.scalar (-E.F i j k) := by
  change Gluing.scalar (-(E.F i j k - S.c i j)) = _
  rw [← Gluing.scalar_add,neg_sub,sub_eq_add_neg]

theorem second (i j k) : (E.residual S).inv j i k =
    Gluing.scalar (S.c i j) * Gluing.scalar (-P.O i j - E.F j i k) := by
  rw [E.first,← Gluing.scalar_add,← Gluing.scalar_add,← S.swap]
  congr 1
  abel

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]

def rawLeft (Y : A →ₗ[ℂ] ℤ → End ℂ M) (a b c : G)
    (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) •
    (Gluing.scalar (-E.F a b c) • Y u (l*2+k-i*2) (Y v (m+i*2) x) -
      negOnePow l • (Gluing.scalar (-P.O a b - E.F b a c) • Y v (l*2+m-i*2) (Y u (k+i*2) x)))

theorem raw_eq (Y : A →ₗ[ℂ] ℤ → End ℂ M) (a b c : G)
    (u v : A) (x : M) (l k m i : ℤ) :
    before (E.residual S) Y a b c u v x l k m i =
      Gluing.scalar (S.c a b) • E.rawLeft Y a b c u v x l k m i := by
  unfold before rawLeft
  rw [E.second S a b c,E.first]
  module

end Extension
#print axioms Extension.raw_eq
end MonsterRoute.Fractional.Column
