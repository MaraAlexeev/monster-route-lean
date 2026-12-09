import FusionShift

/-! Start with an unstructured finite set of simple labels and the vacuum.
Vacuum rows determine the entire commutant. The transpose identity uses
the involution on both indices. It does not assume symmetry of S. -/
noncomputable section
namespace MonsterRoute.Fusion
open Matrix Finset
set_option maxHeartbeats 1200000

structure RowData (J : Type) [Fintype J] [DecidableEq J] [Zero J] where
  n : J → J → J → ℕ
  dual : J → J
  unit : ∀ a y, n a 0 y = if y = a then 1 else 0
  vac : ∀ a b, n a b 0 = if b = dual a then 1 else 0
  S : Mat J
  R : Mat J
  right : S * R = 1
  left : R * S = 1
  d : J → J → ℂ
  eigen : ∀ a, (Matrix.of fun x y => (n a x y : ℂ)) * S = S * diagonal (d a)
  T : J → ℂ
  nz : ∀ x, T x ≠ 0
  same : ∀ x, T (dual x) = T x
  word : (diagonal T * S * diagonal T) * S = S * diagonal (fun x => (T x)⁻¹)

namespace RowData
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J] (D : RowData J)

def N (a : J) : Mat J := Matrix.of fun x y => (D.n a x y : ℂ)
def K : Mat J := diagonal D.T * D.S * diagonal D.T

theorem commute (x y : J) : D.N x * D.N y = D.N y * D.N x :=
  common_basis D.right (D.eigen x) (D.eigen y)

theorem commK (x : J) : D.N x * D.K = D.K * D.N x :=
  common_basis D.right (D.eigen x) D.word

theorem read (x y : J) (M : Mat J) : (D.N x * M) 0 y = M x y := by
  simp [Matrix.mul_apply,N,D.unit]

theorem recover (M : Mat J) (comm : ∀ x, D.N x * M = M * D.N x) (x y : J) :
    M x y = ∑ z, M 0 z * D.N x z y := by
  rw [← D.read x y M,comm,Matrix.mul_apply]

theorem sym (a b c : J) : D.N a b c = D.N b a c := by
  rw [← D.read b c (D.N a),D.commute,D.read]

theorem hit (a : J) : D.N a (D.dual a) 0 = 1 := by simp [N,D.vac]

theorem invol (a : J) : D.dual (D.dual a) = a := by
  have h := D.hit a
  rw [D.sym] at h
  by_contra ne
  simp [N,D.vac,Ne.symm ne] at h

theorem dual_zero : D.dual 0 = 0 := by
  have h := D.hit 0
  rw [D.sym] at h
  by_contra ne
  simp [N,D.unit,Ne.symm ne] at h

theorem at_vac (M : Mat J) (comm : ∀ x, D.N x * M = M * D.N x) (a : J) :
    M a 0 = M 0 (D.dual a) := by
  rw [D.recover M comm]
  simp [N,D.vac]

theorem reflected (a b c : J) : D.N a b c = D.N a (D.dual c) (D.dual b) := by
  have comm (x : J) : D.N x * (D.N a * D.N b) = D.N a * D.N b * D.N x := by
    rw [← mul_assoc,D.commute x a,mul_assoc,D.commute x b,mul_assoc]
  have h := D.at_vac _ comm (D.dual c)
  rw [D.invol,D.read] at h
  rw [D.sym a b,← h,Matrix.mul_apply]
  simp [show ∀ i, D.N b i 0 = (if i = D.dual b then 1 else 0 : ℂ) by
    intro i; simp [N,D.vac]]

theorem transpose_rule (M : Mat J) (comm : ∀ x, D.N x * M = M * D.N x) (x y : J) :
    M x y = M (D.dual y) (D.dual x) := by
  rw [D.recover M comm x,D.recover M comm (D.dual y)]
  apply sum_congr rfl
  intro i _
  rw [D.sym x i,D.reflected i x y,D.sym i (D.dual y)]

theorem entry (x y : J) : D.K x y = D.T x * D.S x y * D.T y := by
  rw [K,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem transpose_S (x y : J) : D.S x y = D.S (D.dual y) (D.dual x) := by
  have h := D.transpose_rule D.K D.commK x y
  rw [D.entry,D.entry,D.same,D.same] at h
  apply mul_left_cancel₀ (D.nz x)
  apply mul_right_cancel₀ (D.nz y)
  rw [h]
  ac_rfl

theorem character (x y : J) : D.S x y = D.S 0 y * D.d x y := by
  have h : D.N x * D.S = D.S * diagonal (D.d x) := D.eigen x
  rw [← D.read x y D.S,h,Matrix.mul_diagonal]

theorem first (y : J) : D.S 0 y ≠ 0 := by
  intro z
  have h := congrArg (fun M : Mat J => M y y) D.left
  change (D.R * D.S) y y = (1 : Mat J) y y at h
  have e (x : J) : D.S x y = 0 := by rw [D.character,z,zero_mul]
  simp [Matrix.mul_apply,e] at h

theorem first_col (x : J) : D.S x 0 ≠ 0 := by
  rw [D.transpose_S,D.dual_zero]
  exact D.first _

theorem independent (c : J → ℂ) (h : ∀ y, ∑ x, c x * D.S x y = 0) (x : J) :
    c x = 0 := by
  have a : c ᵥ* D.S = 0 := funext h
  have b := congrArg (fun w : J → ℂ => w ᵥ* D.R) a
  change (c ᵥ* D.S) ᵥ* D.R = (0 : J → ℂ) ᵥ* D.R at b
  rw [Matrix.vecMul_vecMul,D.right,Matrix.vecMul_one,Matrix.zero_vecMul] at b
  exact congrFun b x

#print axioms reflected
#print axioms transpose_S
#print axioms first_col
#print axioms independent
end RowData
end MonsterRoute.Fusion
