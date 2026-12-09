import RowAxis
import RowTranslate
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A primitive grade has a free horizontal orbit. Its product with
the vacuum partner has no other channel, hence it acts by permutation. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]
    {n : ℕ} [NeZero n] {D : RowData J}

namespace Translation
variable (P Q : Translation D)

theorem rates (k : ℕ) (x : J) :
    Q.ratio ((P.power k).p x) = Q.ratio (P.p 0) ^ k * Q.ratio x := by
  induction k with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ k ih => rw [power_apply,rate,ih,pow_succ',mul_assoc]

theorem symmetric : Q.ratio (P.p 0) = P.ratio (Q.p 0) := by
  rw [ratio,ratio,P.commute_at,mul_comm (D.T (Q.p 0)) (D.T (P.p 0))]

theorem twist_step (x : J) :
    D.T (P.p x) / D.T 0 = (D.T (P.p 0) / D.T 0) * (D.T x / D.T 0) * P.ratio x := by
  rw [ratio]
  have a := D.nz 0
  have b := D.nz (P.p 0)
  have c := D.nz x
  field_simp

theorem central_square : P.ratio (P.p 0) = (D.T (P.p 0) / D.T 0)^2 := by
  have h := P.twist_step (D.dual (P.p 0))
  rw [P.dual_image,D.same,div_self (D.nz 0)] at h
  apply mul_right_cancel₀ (P.nonzero (D.dual (P.p 0)))
  rw [P.dual,pow_two,h.symm]

theorem quadratic (k : ℕ) :
    D.T ((P.power k).p 0) / D.T 0 = (D.T (P.p 0) / D.T 0)^(k^2) := by
  induction k with
  | zero => exact (div_self (D.nz 0)).trans (by simp)
  | succ k ih =>
    rw [power_apply,twist_step,ih,P.rates,P.central_square,P.unit,mul_one,← pow_mul,
      show (k+1)^2 = 1+k^2+2*k by ring,pow_add,pow_add,pow_one]

end Translation

namespace Axis
open scoped Classical
variable (B : Axis D n)

theorem along (k : ℕ) : (B.P.power k).p 0 = B.H k := by
  induction k with
  | zero => rw [Nat.cast_zero,B.zero]; rfl
  | succ k ih => rw [Translation.power_apply,ih,B.advance,Nat.cast_succ]

theorem horizontal : D.T (B.P.p 0) = D.T 0 := by
  rw [← B.zero,B.advance,B.flat,B.flat]

theorem phase (k : ℕ) (x : J) :
    D.T ((B.P.power k).p x) = B.P.ratio x ^ k * D.T x := by
  have w : B.P.ratio (B.P.p 0) = 1 := by
    rw [B.P.central_square,B.horizontal,div_self (D.nz 0),one_pow]
  induction k with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ k ih =>
    have e := B.P.twist_step ((B.P.power k).p x)
    rw [B.horizontal,div_self (D.nz 0),one_mul,ih,B.P.rates,w,one_pow,one_mul,
      div_mul_eq_mul_div] at e
    have f := (div_left_inj' (D.nz 0)).mp e
    rw [Translation.power_apply,f,pow_succ]
    ring

theorem primitive (x : J) (root : IsPrimitiveRoot (B.P.ratio x) n) :
    ∃ Q : Translation D, Q.p 0 = x := by
  apply D.invertible
  intro y live
  have neutral := B.P.grade _ _ _ live
  rw [mul_comm,B.P.dual] at neutral
  obtain ⟨j,rfl⟩ := (B.neutral y).mp neutral
  let Q := B.P.power j.val
  have hj : Q.p 0 = B.H j := (B.along j.val).trans (by rw [ZMod.natCast_zmod_val])
  rw [← hj] at live
  obtain ⟨u,eq⟩ := Q.p.surjective x
  have live' : D.N (D.dual x) (Q.p u) (Q.p 0) ≠ 0 := by rw [eq]; exact live
  rw [Q.move] at live'
  have same : u = x := by
    by_contra ne
    simp [N,D.vac,D.invol,ne] at live'
  subst u
  have t := B.phase j.val x
  rw [show (B.P.power j.val).p x = x from eq] at t
  have z : B.P.ratio x ^ j.val = 1 :=
    mul_right_cancel₀ (D.nz x) (t.symm.trans (one_mul _).symm)
  have l : j.val = 0 := root.pow_inj j.val_lt (NeZero.pos n) (z.trans (pow_zero _).symm)
  have e : j = 0 := by rw [← ZMod.natCast_zmod_val j,l,Nat.cast_zero]
  rw [e,B.zero]

#print axioms Translation.quadratic
#print axioms primitive
end Axis
end MonsterRoute.Fusion.RowData
