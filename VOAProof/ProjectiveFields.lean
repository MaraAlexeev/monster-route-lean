import GluePeriods
import VOA.Core.Skew
import VOA.Core.FieldOps

/-! Integral fields before scalar normalization. Our exchange convention
is written out in 'defect'. The coefficient group uses additive notation
for multiplication of complex units. -/
noncomputable section
namespace MonsterRoute.Gluing
open VOA Module
set_option maxHeartbeats 800000
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A]

abbrev Phase := Additive ℂˣ
def scalar (a : Phase) : ℂ := a.toMul.val
@[simp] theorem scalar_zero : scalar 0 = 1 := rfl
theorem scalar_add (a b : Phase) : scalar (a+b) = scalar a * scalar b := rfl
theorem scalar_ne (a : Phase) : scalar a ≠ 0 := a.toMul.ne_zero

def exchange (P : Cocycle G Phase) (i j k : G) :=
  P.F i j k - P.F j i k - P.O i j

omit [Fintype G] in
theorem cancel_exchange {P : Cocycle G Phase} (S : P.Solution) (i j k : G) :
    scalar (S.c j k) * scalar (S.c i (j+k)) * scalar (exchange P i j k) =
      scalar (S.c i k) * scalar (S.c j (i+k)) := by
  rw [← scalar_add,← scalar_add,← scalar_add]
  apply congrArg scalar
  unfold exchange
  have t := S.assoc j i k
  rw [add_comm j i] at t
  linear_combination (norm := abel) t - S.assoc i j k + S.swap i j

def defect (Y : A →ₗ[ℂ] FormalDist (End ℂ A)) (r : ℂ) (x y z : A) : FormalDist₂ A :=
  fun m n => Y x m (Y y n z) - r • Y y n (Y x m z)

/-- Orthogonal sector projections and fields with a scalar exchange law.
All assumptions here are on the original fields. In particular ordinary
locality is a conclusion of the construction. -/
structure Fields (G A : Type) [AddCommGroup G] [Fintype G] [AddCommGroup A] [Module ℂ A] where
  P : Cocycle G Phase
  proj : G → End ℂ A
  total : ∀ x, ∑ i, proj i x = x
  idem : ∀ i x, proj i (proj i x) = proj i x
  off : ∀ i j, i ≠ j → ∀ x, proj i (proj j x) = 0
  Y : A →ₗ[ℂ] FormalDist (End ℂ A)
  shifts : ∀ i j x y, proj i x = x → proj j y = y → ∀ m, proj (i+j) (Y x m y) = Y x m y
  braided : ∀ i j x y, proj i x = x → proj j y = y →
    ∃ N : ℕ, ∀ k z, proj k z = z → mulBySubPow N (defect Y (scalar (exchange P i j k)) x y z) = 0

namespace Fields
variable (D : Fields G A) (S : D.P.Solution)

def diag (i : G) : End ℂ A := ∑ j, scalar (S.c i j) • D.proj j

theorem diag_apply (i : G) (x : A) :
    D.diag S i x = ∑ j, scalar (S.c i j) • D.proj j x := by
  simp only [diag,LinearMap.sum_apply,LinearMap.smul_apply]

theorem diag_on (i j : G) (x : A) (hx : D.proj j x = x) :
    D.diag S i x = scalar (S.c i j) • x := by
  classical
  rw [diag_apply,Finset.sum_eq_single j, hx]
  · intro t _ nt
    rw [← hx,D.off t j nt,smul_zero]
  · simp

theorem diag_zero (x : A) : D.diag S 0 x = x := by simp [diag_apply,S.first,D.total]

def corrected : A →ₗ[ℂ] FormalDist (End ℂ A) where
  toFun x m := ∑ i, D.Y (D.proj i x) m * D.diag S i
  map_add' x y := by
    apply FormalDist.ext
    intro m
    change _ = (∑ i, D.Y (D.proj i x) m * D.diag S i) + ∑ i, D.Y (D.proj i y) m * D.diag S i
    simp only [map_add]
    change (∑ i, (D.Y (D.proj i x) m + D.Y (D.proj i y) m) * D.diag S i) = _
    rw [← Finset.sum_add_distrib]
    simp only [add_mul]
  map_smul' a x := by
    apply FormalDist.ext
    intro m
    change _ = a • ∑ i, D.Y (D.proj i x) m * D.diag S i
    simp only [map_smul,Finset.smul_sum]
    change (∑ i, (a • D.Y (D.proj i x) m) * D.diag S i) = _
    simp only [smul_mul_assoc]

theorem on_piece (i : G) (x : A) (hx : D.proj i x = x) (m : ℤ) :
    D.corrected S x m = D.Y x m * D.diag S i := by
  classical
  change (∑ j, D.Y (D.proj j x) m * D.diag S j) = _
  rw [Finset.sum_eq_single i,hx]
  · intro j _ ne
    rw [← hx,D.off j i ne,map_zero]
    exact zero_mul _
  · simp

theorem neutral (x : A) (hx : D.proj 0 x = x) : D.corrected S x = D.Y x := by
  apply FormalDist.ext
  intro m
  rw [on_piece _ _ 0 x hx]
  exact LinearMap.ext (fun y => congrArg (D.Y x m) (D.diag_zero S y))

theorem product (i j : G) (x y : A) (hx : D.proj i x = x) (hy : D.proj j y = y) (m : ℤ) :
    D.corrected S x m y = scalar (S.c i j) • D.Y x m y := by
  rw [on_piece _ _ i x hx,End.mul_apply,diag_on _ _ i j y hy,map_smul]

end Fields
#print axioms cancel_exchange
#print axioms Fields.neutral
#print axioms Fields.product
end MonsterRoute.Gluing
