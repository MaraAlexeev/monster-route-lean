import TwoOscillators

/-! The number of oscillator monomials below an energy bound is finite
even though the alphabet contains infinitely many frequencies. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Finsupp

def degree (w : Word) : ℕ := w.sum fun i k => k * (i.2+1)

@[simp] theorem degree_zero : degree 0 = 0 := by simp [degree]

theorem degree_add (u v : Word) : degree (u+v) = degree u + degree v := by
  unfold degree
  exact sum_add_index' (by simp) (by simp [add_mul])

@[simp] theorem degree_step (i : Letter) : degree (step i) = i.2+1 := by
  simp [degree,step]

theorem cost_le (w : Word) (i : Letter) : w i * (i.2+1) ≤ degree w := by
  by_cases z : w i = 0
  · simp [z]
  exact Finset.single_le_sum (f := fun j => w j * (j.2+1)) (fun _ _ => Nat.zero_le _)
    (mem_support_iff.mpr z)

theorem count_le (w : Word) (i : Letter) : w i ≤ degree w :=
  le_trans (by rw [Nat.mul_succ];omega : w i ≤ w i * (i.2+1)) (cost_le w i)

theorem frequency_lt (w : Word) (i : Letter) (nz : w i ≠ 0) : i.2 < degree w :=
  by
    have h := Nat.mul_le_mul_right (i.2+1) (show 1 ≤ w i by omega)
    rw [one_mul] at h
    exact h.trans (cost_le w i)

theorem degree_eq_zero {w : Word} (h : degree w = 0) : w = 0 :=
  Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h ▸ count_le w i)

theorem finite_words (k : ℕ) : Finite {w : Word // degree w ≤ k} := by
  let code : {w : Word // degree w ≤ k} → Bool → Fin k → Fin (k+1) :=
    fun w c j => ⟨w.val (c,j.val),Nat.lt_succ_of_le ((count_le _ _).trans w.property)⟩
  apply Finite.of_injective code
  intro x y h
  apply Subtype.ext
  apply Finsupp.ext
  rintro ⟨c,j⟩
  by_cases a : j < k
  · exact congrArg Fin.val (congrFun (congrFun h c) ⟨j,a⟩)
  have z (v : {w : Word // degree w ≤ k}) : v.val (c,j) = 0 := by
    by_contra ne
    exact a ((frequency_lt _ _ ne).trans_le v.property)
  exact (z x).trans (z y).symm

#print axioms finite_words
#print axioms degree_add
end MonsterRoute.Oscillators
end
