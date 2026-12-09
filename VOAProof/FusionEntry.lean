import FusionShift

/-! Two holomorphic axis sums determine the vacuum column. The
matrix TST has the same eigenvectors as fusion, so translating that
one column gives all the entries with their phases. -/
noncomputable section
namespace MonsterRoute.Fusion
open Three Matrix Finset AddChar
variable {p : ℕ} [hp : Fact p.Prime] {S R : Mat (Plane p)}
    {m : Plane p → Plane p → ℕ} {d : Plane p → Plane p → ℂ}

private theorem axis (row : ZMod p → Plane p)
    (add : ∀ i j, row (i+j) = row i + row j)
    (sum : ∑ j, S (row j) 0 = 1)
    (scale : ∀ a x, S (a+x) 0 = S x 0 * d a 0) (i : ZMod p) :
    d (row i) 0 = 1 := by
  calc
    d (row i) 0 = (∑ j, S (row j) 0) * d (row i) 0 := by rw [sum,one_mul]
    _ = ∑ j, S (row (i+j)) 0 := by simp only [sum_mul,add,scale (row i)]
    _ = 1 := (Equiv.sum_comp (Equiv.addLeft i) (fun j => S (row j) 0)).trans sum

theorem vacuum_column (one : ∀ a x, m a x = 1)
    (eig : ∀ a, shift m a * S = S * diagonal (d a))
    (h : ∑ j, S (0,j) 0 = 1) (v : ∑ i, S (i,0) 0 = 1) (x : Plane p) :
    S x 0 = 1/(p:ℂ) := by
  have scale (a y) : S (a+y) 0 = S y 0 * d a 0 := by
    have e := congrFun (congrFun (eig a) y) 0
    simpa only [shift_mul,one,Nat.cast_one,one_mul,Matrix.mul_diagonal] using e
  have l := axis (fun j => (0,j)) (by intros; simp) h scale
  have r := axis (fun i => (i,0)) (by intros; simp) v scale
  have same (i j : ZMod p) : S (i,j) 0 = S 0 0 := by
    have t := scale (i,0) (0,j)
    have u := scale (0,j) 0
    simp only [Prod.mk_add_mk,add_zero,zero_add,l,r,mul_one] at t u
    exact t.trans u
  rw [show S x 0 = S 0 0 from same x.1 x.2]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mpr
  simp only [same 0,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  exact (mul_comm _ _).trans h

def phase (x : Plane p) := ZMod.stdAddChar (x.1*x.2)
def cross (x y : Plane p) := ZMod.stdAddChar (-(x.1*y.2+x.2*y.1))

theorem phase_cross (x y : Plane p) : phase (x-y) = phase x * cross x y * phase y := by
  simp only [phase,cross,Prod.fst_sub,Prod.snd_sub,← map_add_eq_mul]
  congr 1
  ring

theorem split_entry (inv : S * R = 1) (unit : ∀ a, m a 0 = 1)
    (vac : ∀ a, m (-a) a = 1)
    (eig : ∀ a, shift m a * S = S * diagonal (d a))
    (h : ∑ j, S (0,j) 0 = 1) (v : ∑ i, S (i,0) 0 = 1)
    (b : Plane p → ℂ)
    (modular : (diagonal phase * S * diagonal phase) * S = S * diagonal b)
    (x y : Plane p) : S x y = cross x y / p := by
  have one := multiplicities inv unit vac eig
  have e := translated inv one eig modular x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,
    vacuum_column one eig h v,phase_cross] at e
  have nz (i : Plane p) : phase i ≠ 0 := by
    intro eq
    have t : ZMod.stdAddChar (i.1*i.2) * ZMod.stdAddChar (-(i.1*i.2)) = 1 := by
      rw [← map_add_eq_mul,add_neg_cancel]; simp
    change ZMod.stdAddChar (i.1*i.2) = 0 at eq
    rw [eq,zero_mul] at t
    exact zero_ne_one t
  apply mul_left_cancel₀ (nz x)
  apply mul_right_cancel₀ (nz y)
  rw [e,show phase (0 : Plane p) = 1 by simp [phase]]
  ring

#print axioms vacuum_column
#print axioms split_entry
end MonsterRoute.Fusion
