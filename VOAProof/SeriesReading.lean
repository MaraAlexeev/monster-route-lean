import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import HeatProfile
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Transfer polynomial identities from absolutely convergent scalar
entries to their values. Nothing here requires that a formal vector
annihilated by the matrix itself have a convergent expansion. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries
abbrev Series := PowerSeries ℂ

def reads (q : ℂ) (f : Series) (z : ℂ) : Prop :=
  HasSum (fun n => coeff n f * q^n) z

namespace reads
variable {q : ℂ} {f g : Series} {a b : ℂ}

theorem const (q a : ℂ) : reads q (C a) a := by
  unfold reads
  have h : HasSum (fun n => coeff n (C a) * q^n) (coeff 0 (C a) * q^0) :=
    hasSum_single 0 (fun n hn => by simp [coeff_C,hn])
  simpa using h

theorem zero (q : ℂ) : reads q 0 0 := by simpa using const q 0
theorem one (q : ℂ) : reads q 1 1 := by simpa using const q 1

theorem add (x : reads q f a) (y : reads q g b) : reads q (f+g) (a+b) := by
  unfold reads at *
  simpa [add_mul] using x.add y

theorem neg (x : reads q f a) : reads q (-f) (-a) := by
  unfold reads at *
  simpa using x.neg

theorem mul (x : reads q f a) (y : reads q g b) : reads q (f*g) (a*b) := by
  unfold reads at *
  have hx := x.summable.norm
  have hy := y.summable.norm
  have t := (summable_norm_sum_mul_antidiagonal_of_summable_norm hx hy).of_norm
  rw [← x.tsum_eq,← y.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy]
  refine t.hasSum.congr_fun (fun n => ?_)
  rw [coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij h
  have e : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp h
  rw [← e,pow_add]
  ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Series} {a : ι → ℂ}
    (h : ∀ i ∈ s, reads q (f i) (a i)) : reads q (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero q
  | @insert i s ne ih =>
    rw [sum_insert ne,sum_insert ne]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Series} {a : ι → ℂ}
    (h : ∀ i ∈ s, reads q (f i) (a i)) : reads q (∏ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one q
  | @insert i s ne ih =>
    rw [prod_insert ne,prod_insert ne]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι Series} {B : Matrix ι ι ℂ}
    (h : ∀ i j, reads q (M i j) (B i j)) : reads q M.det B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply sum
  intro σ _
  apply mul
  · simpa only [map_intCast] using const q ((Equiv.Perm.sign σ : ℤ) : ℂ)
  · exact prod _ fun i _ => h _ _

theorem ne (x : reads q f a) (nz : a ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact nz (HasSum.unique x (zero q))

end reads
#print axioms reads.det
end MonsterRoute.Heat
