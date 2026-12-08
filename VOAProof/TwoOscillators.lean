import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Abel

/-! Two families of independent bosonic oscillators. Coefficients
take values in any chosen row phase. A letter (c,j) has frequency j+1. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module Finsupp
set_option maxHeartbeats 1600000
variable {M : Type} [AddCommGroup M] [Module ℂ M]

abbrev Letter := Bool × ℕ
abbrev Word := Letter →₀ ℕ
abbrev Space (M : Type) [Zero M] := Word →₀ M

def step (i : Letter) : Word := single i 1

def ground : M →ₗ[ℂ] Space M := lsingle 0

def create (i : Letter) : End ℂ (Space M) :=
  lsum ℂ fun m => lsingle (m+step i)

def erase (i : Letter) : End ℂ (Space M) :=
  lsum ℂ fun m => (m i : ℂ) • lsingle (m-step i)

theorem create_word (i : Letter) (m : Word) (x : M) :
    create i (single m x) = single (m+step i) x := lsum_single ℂ _ _ _

theorem erase_word (i : Letter) (m : Word) (x : M) :
    erase i (single m x) = (m i : ℂ) • single (m-step i) x := lsum_single ℂ _ _ _

theorem step_le (i : Letter) {m : Word} (h : m i ≠ 0) : step i ≤ m := by
  intro j
  by_cases e : i = j
  · subst j
    simpa [step] using (show 1 ≤ m i by omega)
  simp [step,single_eq_of_ne' e]

theorem erase_at (i : Letter) (f : Space M) (m : Word) :
    erase i f m = ((m i:ℂ)+1) • f (m+step i) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g h k => simp only [map_add,Finsupp.add_apply,h,k,smul_add]
  | single a x =>
    rw [erase_word,Finsupp.smul_apply]
    by_cases e : a = m+step i
    · subst a
      simp [step]
    rw [single_eq_of_ne' e,smul_zero]
    by_cases h : a i = 0
    · rw [h,Nat.cast_zero,zero_smul]
    have ne : a-step i ≠ m := fun eq => e (by rw [← eq,tsub_add_cancel_of_le (step_le i h)])
    rw [single_eq_of_ne' ne,smul_zero]

theorem highest (f : Space M) : (∀ i, erase i f = 0) ↔ f = ground (f 0) := by
  constructor
  · intro h
    ext m
    by_cases z : m = 0
    · subst m
      simp [ground]
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! no
      exact z (Finsupp.ext no)
    have eq := erase_at i f (m-step i)
    rw [h,Finsupp.zero_apply,tsub_add_cancel_of_le (step_le i hi)] at eq
    have nz : (((m-step i) i : ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ((m-step i) i)
    have dead := (smul_eq_zero.mp eq.symm).resolve_left nz
    rw [dead]
    exact (single_eq_of_ne' (Ne.symm z)).symm
  intro h i
  rw [h]
  change erase i (single 0 (f 0)) = 0
  rw [erase_word,Finsupp.zero_apply,Nat.cast_zero,zero_smul]

theorem creates (i j : Letter) (f : Space M) :
    create i (create j f) = create j (create i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g h k => simp only [map_add,h,k]
  | single m x => simp only [create_word,add_right_comm m (step j) (step i)]

theorem erases (i j : Letter) (f : Space M) :
    erase i (erase j f) = erase j (erase i f) := by
  by_cases e : i = j
  · rw [e]
  ext m
  rw [erase_at,erase_at,erase_at,erase_at,add_right_comm m (step j) (step i)]
  simp only [Finsupp.add_apply,step,single_eq_of_ne' e,single_eq_of_ne' (Ne.symm e),add_zero]
  exact smul_comm _ _ _

theorem same (i : Letter) (f : Space M) :
    erase i (create i f) = create i (erase i f) + f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g h k => rw [map_add,map_add,h,k,map_add,map_add];abel
  | single m x =>
    rw [create_word,erase_word,add_tsub_cancel_right,Finsupp.add_apply,show step i i = 1 by simp [step],
      Nat.cast_add,Nat.cast_one,add_smul,one_smul,erase_word,map_smul,create_word]
    by_cases h : m i = 0
    · rw [h,Nat.cast_zero,zero_smul,zero_smul]
    rw [tsub_add_cancel_of_le (step_le i h)]

theorem different {i j : Letter} (e : i ≠ j) (f : Space M) :
    erase i (create j f) = create j (erase i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g h k => simp only [map_add,h,k]
  | single m x =>
    rw [create_word,erase_word,Finsupp.add_apply,show step j i = 0 from single_eq_of_ne' (Ne.symm e),
      add_zero,erase_word,map_smul,create_word]
    by_cases h : m i = 0
    · rw [h,Nat.cast_zero,zero_smul,zero_smul]
    rw [add_comm m,add_tsub_assoc_of_le (step_le i h),add_comm (step j)]

#print axioms highest
#print axioms creates
#print axioms erases
#print axioms same
#print axioms different
end MonsterRoute.Oscillators
end
