import RowLabels

/-! It is enough to exclude wrong channels when the horizontal
generator acts on the horizontal row itself. No action on the
other labels, dual indexing or nonzero channel is supplied. -/
noncomputable section
namespace MonsterRoute.Fusion.RowData
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {J : Type} [Fintype J] [DecidableEq J] [Zero J]
    {n : ℕ} [NeZero n] (D : RowData J)

theorem live (a b : J) : ∃ z, D.N a b z ≠ 0 := by
  by_contra! no
  have e : D.N b * D.N a = 0 := by
    apply D.equal_of_row (D.mult_commutes b a) (fun _ => by simp)
    intro z
    rw [D.read,no]
    rfl
  have z : ∑ i, D.n b (D.dual b) i * D.n a i a = 0 := by
    have h : (D.N b * D.N a) (D.dual b) a = 0 := by rw [e]; rfl
    simp only [Matrix.mul_apply,N,of_apply] at h
    exact_mod_cast h
  have le := single_le_sum (f := fun i => D.n b (D.dual b) i * D.n a i a)
    (fun _ _ => Nat.zero_le _) (mem_univ (0 : J))
  simp [z,D.vac,D.unit] at le

theorem horizontal (H : ZMod n ↪ J) (zero : H 0 = 0)
    (flat : ∀ j, D.T (H j) = D.T 0)
    (source : ∀ y, ∑ j, D.S (H j) y = if y ∈ Set.range H then 1 else 0)
    (support : ∀ j y, D.N (H 1) (H j) y ≠ 0 → y = H (j+1)) :
    ∃ B : Axis D n, B.H = H := by
  obtain ⟨z,v⟩ := D.live (H 1) (H (-1))
  have e := support _ _ v
  rw [neg_add_cancel,zero] at e
  subst z
  have dual : D.dual (H 1) = H (-1) := by
    by_contra ne
    simp [N,D.vac,Ne.symm ne] at v
  obtain ⟨P,base⟩ := D.invertible (H 1) (by
    intro y h
    rw [D.sym,dual] at h
    simpa [zero] using support _ _ h)
  have step (j : ZMod n) : P.p (H j) = H (j+1) :=
    support j _ (by rw [← base,P.rule,ite_eq_left rfl]; exact one_ne_zero)
  have run (k : ℕ) (j : ZMod n) : (P.power k).p (H j) = H (j+k) := by
    induction k with
    | zero => rw [Nat.cast_zero,add_zero]; rfl
    | succ k ih => rw [Translation.power_apply,ih,step,Nat.cast_succ,add_assoc]
  refine ⟨⟨P,H,zero,step,?_,flat,source⟩,rfl⟩
  intro j
  let Q := P.power j.val
  have a : Q.p 0 = H j := by
    change (P.power j.val).p 0 = _
    rw [← zero,run,zero_add,ZMod.natCast_zmod_val]
  apply Q.p.injective
  have b : Q.p (H (-j)) = 0 := by
    change (P.power j.val).p _ = _
    rw [run,ZMod.natCast_zmod_val,neg_add_cancel,zero]
  rw [b,← a,Q.dual_image]

#print axioms live
#print axioms horizontal
end MonsterRoute.Fusion.RowData
