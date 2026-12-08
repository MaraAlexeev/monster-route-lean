import FusionShift
import VOA.Huang.VerlindeFusion
import Mathlib.Tactic.FinCases

/-! A transparent label must be the vacuum. There is no assumption
that the labels form a group or that the S matrix is symmetric. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA Matrix Finset VOA.Huang.VerlindeFusion
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

theorem modular_word :
    ModularGroup.T * ModularGroup.S * ModularGroup.T * ModularGroup.S * ModularGroup.T =
      ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem cancel_both {T R X Y : Mat J} (l : R*T = 1) (r : T*R = 1)
    (eq : T*X*T = T*Y*T) : X = Y := by
  have e := congrArg (fun Z => R*Z*R) eq
  change R*(T*X*T)*R = R*(T*Y*T)*R at e
  simp only [← mul_assoc,l,one_mul] at e
  simpa only [mul_assoc,r,mul_one] using e

theorem diagonal_of_commuting {S R T V N : Mat J} {d b : J → ℂ}
    (inv : S*R = 1) (linv : R*S = 1) (left : V*T = 1) (right : T*V = 1)
    (word : T*S*T*S*T = S) (v : V = diagonal b)
    (eig : N*S = S*diagonal d) (comm : N*T = T*N) : N = diagonal d := by
  have k : T*S*T*S = S*diagonal b := by
    rw [← v]
    exact (show T*S*T*S = T*S*T*S*T*V by rw [mul_assoc _ T V,right,mul_one]).trans
      (congrArg (fun Z => Z*V) word)
  have e := common_basis inv eig k
  have ns : N*S = S*N := by
    apply cancel_both left right
    calc
      _ = N*(T*S*T) := by simp only [← mul_assoc,← comm]
      _ = (T*S*T)*N := e
      _ = T*(S*N)*T := by simp only [mul_assoc,← comm]
  rw [ns] at eig
  simpa only [← mul_assoc,linv,one_mul] using congrArg (fun X => R*X) eig

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

theorem vacuum_of_preserves_T (D : ModularData U J) (o i : J)
    (unit : ∀ y, famFusion D i o y = if y = i then 1 else 0)
    (eigen : ∀ z, ∃ μ : ℂ, ∀ x, ∑ y, (famFusion D i x y : ℂ) * D.repS y z =
      μ * D.repS x z)
    (pres : ∀ x y, famFusion D i x y ≠ 0 →
      modularTEntry U (D.h x) = modularTEntry U (D.h y)) : i = o := by
  let N : Mat J := fun x y => famFusion D i x y
  let t := fun x => modularTEntry U (D.h x)
  have tr : D.rep ModularGroup.T = diagonal t := D.rep_T
  have ti : D.rep (ModularGroup.T⁻¹) = diagonal (fun x => (t x)⁻¹) := by
    have r : diagonal t * diagonal (fun x => (t x)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal,← diagonal_one]
      congr 1
      funext x
      exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
    rw [← tr] at r
    calc
      _ = D.rep (ModularGroup.T⁻¹) * (D.rep ModularGroup.T *
          diagonal (fun x => (t x)⁻¹)) := by rw [r,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  choose d hd using eigen
  have eig : N * D.rep ModularGroup.S = D.rep ModularGroup.S * diagonal d := by
    ext x y
    rw [Matrix.mul_apply,Matrix.mul_diagonal,mul_comm _ (d y),D.rep_S]
    exact hd y x
  have comm : N * D.rep ModularGroup.T = D.rep ModularGroup.T * N := by
    ext x y
    rw [tr,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    by_cases h : famFusion D i x y = 0
    · simp [N,h]
    · rw [show t x = t y from pres x y h]
  have w := congrArg D.rep modular_word
  simp only [map_mul] at w
  have e := diagonal_of_commuting
    (R := D.rep (ModularGroup.S⁻¹))
    (by rw [← map_mul,mul_inv_cancel,map_one]) (by rw [← map_mul,inv_mul_cancel,map_one])
    (by rw [← map_mul,inv_mul_cancel,map_one]) (by rw [← map_mul,mul_inv_cancel,map_one])
    w ti eig comm
  by_contra ne
  have h : N o i = 1 := by simp [N,unit]
  rw [e] at h
  change (if o = i then d o else 0) = 1 at h
  rw [ite_eq_right (Ne.symm ne)] at h
  exact zero_ne_one h

#print axioms modular_word
#print axioms diagonal_of_commuting
#print axioms vacuum_of_preserves_T
end MonsterRoute.Fusion
