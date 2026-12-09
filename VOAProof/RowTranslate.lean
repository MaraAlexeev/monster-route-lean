import RowRatio

/-! Recognize translations without a group structure on the labels.
A nonnegative integral matrix with nonnegative integral inverse is a
permutation. Checking its inverse needs only one product at the vacuum. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
set_option maxHeartbeats 1900000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]

omit [Zero J] in
private theorem row (A B : J → J → ℕ)
    (ab : ∀ i k, ∑ j, A i j * B j k = if i = k then 1 else 0)
    (ba : ∀ i k, ∑ j, B i j * A j k = if i = k then 1 else 0) (i : J) :
    ∃ j, B j i = 1 ∧ ∀ k, A i k = if k = j then 1 else 0 := by
  have hit := ab i i
  rw [ite_eq_left rfl] at hit
  obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, A i j * B j i ≠ 0 by rw [hit]; decide)
  have le : A i j * B j i ≤ 1 := by
    rw [← hit]
    exact single_le_sum (f := fun k => A i k * B k i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have one : A i j * B j i = 1 := by omega
  have a : A i j = 1 := Nat.eq_one_of_dvd_one ⟨_,one.symm⟩
  rw [a,one_mul] at one
  refine ⟨j,one,fun k => ?_⟩
  split
  · next e => subst k; exact a
  · next ne =>
      have le : B j i * A i k ≤ ∑ l, B j l * A l k :=
        single_le_sum (f := fun l => B j l * A l k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [ba,ite_eq_right (Ne.symm ne),one,one_mul] at le
      exact Nat.eq_zero_of_le_zero le

variable (D : RowData J)

theorem equal_of_row {A B : Mat J}
    (a : ∀ i, D.N i * A = A * D.N i) (b : ∀ i, D.N i * B = B * D.N i)
    (e : ∀ i, A 0 i = B 0 i) : A = B := by
  ext x y
  rw [D.recover A a,D.recover B b]
  simp only [e]

theorem mult_commutes (a b i : J) :
    D.N i * (D.N a * D.N b) = D.N a * D.N b * D.N i := by
  rw [← mul_assoc,D.commute i a,mul_assoc,D.commute i b,mul_assoc]

private theorem integral {a b : J} (e : D.N a * D.N b = 1) (i k : J) :
    ∑ j, D.n a i j * D.n b j k = if i = k then 1 else 0 := by
  have h := congrArg (fun M : Mat J => M i k) e
  change (D.N a * D.N b) i k = (1 : Mat J) i k at h
  simp only [Matrix.mul_apply,N,of_apply,Matrix.one_apply] at h
  exact_mod_cast h

theorem invertible (a : J) (opp : ∀ y, D.N (D.dual a) a y ≠ 0 → y = 0) :
    ∃ P : Translation D, P.p 0 = a := by
  have e : D.N a * D.N (D.dual a) = 1 := by
    apply D.equal_of_row (D.mult_commutes _ _) (fun i => by simp)
    intro y
    rw [D.read,Matrix.one_apply]
    split
    · next h => subst y; rw [D.sym,D.hit]
    · next h => exact Classical.byContradiction fun nz => h (opp y nz).symm
  choose p rev rule using row (D.n a) (D.n (D.dual a)) (D.integral e)
    (D.integral ((D.commute _ _).trans e))
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have le : D.n a i (p i) * D.n (D.dual a) (p i) j ≤
        ∑ k, D.n a i k * D.n (D.dual a) k j :=
      single_le_sum (f := fun k => D.n a i k * D.n (D.dual a) k j)
        (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [D.integral e,ite_eq_right ne,rule,ite_eq_left rfl,eq,rev] at le
    omega
  let f := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
  have base : f 0 = a := by
    change p 0 = a
    have h := rule 0 a
    rw [D.unit,ite_eq_left rfl] at h
    by_contra ne
    simp [Ne.symm ne] at h
  refine ⟨⟨f,fun x y => ?_⟩,base⟩
  rw [base]
  change (D.n a x y : ℂ) = if y = p x then 1 else 0
  simp [rule]

namespace Translation
variable {D : RowData J} (P Q : Translation D)

theorem move (a x y : J) : D.N a (P.p x) (P.p y) = D.N a x y := by
  rw [← P.shift _ _ (D.N a),D.commute,P.shift_col]

theorem at_label (x y : J) : D.N x (P.p 0) y = if y = P.p x then 1 else 0 := by
  rw [D.sym,P.rule]

theorem commute_at : P.p (Q.p 0) = Q.p (P.p 0) := by
  by_contra ne
  have h := P.at_label (Q.p 0) (P.p (Q.p 0))
  rw [Q.rule,ite_eq_right ne,ite_eq_left rfl] at h
  exact zero_ne_one h

def compose : Translation D where
  p := P.p * Q.p
  rule := by
    intro x y
    obtain ⟨z,rfl⟩ := P.p.surjective y
    change D.N (P.p (Q.p 0)) x (P.p z) = if P.p z = P.p (Q.p x) then 1 else 0
    rw [D.sym,P.move,Q.at_label]
    simp only [P.p.injective.eq_iff]

def identity (D : RowData J) : Translation D where
  p := 1
  rule := by
    intro x y
    change D.N 0 x y = if y = x then 1 else 0
    rw [D.sym]
    simp [N,D.unit]

def power : ℕ → Translation D
  | 0 => identity D
  | k+1 => P.compose (power k)

theorem power_apply (k : ℕ) (x : J) : (P.power (k+1)).p x = P.p ((P.power k).p x) := rfl

theorem dual_image : P.p (D.dual (P.p 0)) = 0 := by
  by_contra ne
  have h := D.hit (P.p 0)
  rw [P.rule,ite_eq_right (Ne.symm ne)] at h
  exact zero_ne_one h

theorem rate (x : J) : Q.ratio (P.p x) = Q.ratio (P.p 0) * Q.ratio x :=
  Q.grade _ _ _ (by rw [P.rule,ite_eq_left rfl]; exact one_ne_zero)

end Translation

#print axioms invertible
#print axioms Translation.compose
#print axioms Translation.rate
end MonsterRoute.Fusion.RowData
