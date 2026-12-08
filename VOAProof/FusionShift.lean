import ThreeLabels

/-! Recover permutation fusion matrices from their support and the
vacuum coefficients. A second matrix with the same eigenvectors then
has translation-invariant entries. -/
noncomputable section
namespace MonsterRoute.Fusion
open Matrix Finset
variable {D : Type} [Fintype D] [DecidableEq D] [AddCommGroup D]
abbrev Mat (D : Type) := Matrix D D ℂ

omit [AddCommGroup D] in
theorem common_basis {S R A B : Mat D} (inv : S * R = 1)
    {a b : D → ℂ} (u : A * S = S * diagonal a) (v : B * S = S * diagonal b) :
    A * B = B * A := by
  have e : diagonal a * diagonal b = diagonal b * diagonal a := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  calc
    A * B = (A * (B * S)) * R := by simp only [mul_assoc,inv,mul_one]
    _ = (B * (A * S)) * R := by
      rw [v,← mul_assoc,u,mul_assoc S,e,← mul_assoc S,← v,mul_assoc B S,← u]
    _ = B * A := by simp only [mul_assoc,inv,mul_one]

def shift (m : D → D → ℕ) (a : D) : Mat D :=
  Matrix.of fun x y => if y = a+x then (m a x : ℂ) else 0

theorem shift_mul (m : D → D → ℕ) (a : D) (M : Mat D) (x y : D) :
    (shift m a * M) x y = m a x * M (a+x) y := by
  simp [Matrix.mul_apply,shift]

theorem mult_shift (m : D → D → ℕ) (a : D) (M : Mat D) (x y : D) :
    (M * shift m a) x y = M x (y-a) * m a (y-a) := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (y-a) (mem_univ _)]
  · simp [shift]
  · intro i _ ne
    have h : y ≠ a+i := fun e => ne (by rw [e,add_comm a,add_sub_cancel_right])
    simp [shift,h]

variable {S R : Mat D} {m : D → D → ℕ} {d : D → D → ℂ}

theorem multiplicities (inv : S * R = 1) (unit : ∀ a, m a 0 = 1)
    (vac : ∀ a, m (-a) a = 1)
    (eig : ∀ a, shift m a * S = S * diagonal (d a)) (a x : D) :
    m a x = 1 := by
  let P := shift m a * shift m (-a)
  have comm : shift m x * P = P * shift m x := by
    unfold P
    rw [← mul_assoc,common_basis inv (eig x) (eig a),mul_assoc,
      common_basis inv (eig x) (eig (-a)),← mul_assoc]
  have e := congrFun (congrFun comm 0) x
  rw [shift_mul,mult_shift,unit,sub_self,unit] at e
  simp only [Nat.cast_one,one_mul,mul_one,add_zero] at e
  unfold P at e
  rw [shift_mul,shift_mul] at e
  simp [shift,unit,vac] at e
  have h : m a x * m (-a) (a+x) = 1 := by exact_mod_cast e
  exact Nat.eq_one_of_dvd_one ⟨_,h.symm⟩

theorem translated {K : Mat D} (inv : S * R = 1)
    (one : ∀ a x, m a x = 1) (eig : ∀ a, shift m a * S = S * diagonal (d a))
    {b : D → ℂ} (conj : K * S = S * diagonal b) (x y : D) : K x y = K (x-y) 0 := by
  have e := congrFun (congrFun (common_basis inv (eig y) conj) (x-y)) y
  rw [shift_mul,mult_shift,one,one] at e
  simpa using e

#print axioms multiplicities
#print axioms translated
end MonsterRoute.Fusion
