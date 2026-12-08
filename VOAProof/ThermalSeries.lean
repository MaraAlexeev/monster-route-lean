import RepeatSeries
import ThermalCoefficients

/-! Read the same coefficients in the formal variable and on the
positive imaginary axis. A side of the sum has delays N(n+b). -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries

def nome (N : ℕ) (x : ℝ) : ℂ := (Real.exp (-x/N) : ℝ)

structure Side (N : ℕ) where
  b : ℝ
  pos : 0 < b
  d : ℕ → ℕ
  large : ∀ i, i < d i
  law : ∀ i, (d i:ℝ) = N*((i:ℝ)+b)

namespace Side
variable {N : ℕ} (s : Side N)

theorem geometric (hn : 0 < N) (x : ℝ) (n l : ℕ) :
    nome N x ^ delay s.d (n,l) =
      (Real.exp (-(((n:ℝ)+s.b)*x*((l:ℝ)+1))) : ℝ) := by
  unfold nome delay
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
  congr 2
  push_cast
  rw [s.law]
  have nz : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

def sideSeries (m : ℕ) :=
  repeats s.d (fun n => ((n:ℂ)+1) * ((n:ℂ)+(s.b:ℂ))^m)

theorem side_reads (hn : 0 < N) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    reads (nome N x) (s.sideSeries m)
      ((lambert s.b (m+1) x + (1-s.b)*lambert s.b m x : ℝ) : ℂ) := by
  have sum (p : ℕ) : HasSum (Function.uncurry (term s.b p x)) (lambert s.b p x) := by
    have t := term_sum s.pos hx p
    have h := t.hasSum
    rw [t.tsum_prod] at h
    exact h
  have t := (sum (m+1)).add ((sum m).mul_left (1-s.b))
  apply repeats_reads s.large
  refine (Complex.ofRealCLM.hasSum t).congr_fun ?_
  rintro ⟨n,l⟩
  rw [s.geometric hn]
  simp only [Complex.ofRealCLM_apply,Function.uncurry_apply_pair,term]
  push_cast
  ring

end Side

def thermalSeries {N : ℕ} (neg pos : Side N) (m : ℕ) : Series :=
  C (1 / (m.factorial:ℂ)) * (C ((-1:ℂ)^m) * neg.sideSeries m + pos.sideSeries m)

theorem thermal_reads {N : ℕ} (hn : 0 < N) {a x : ℝ} (hx : 0 < x)
    (neg pos : Side N) (l : neg.b = 1-a) (r : pos.b = 1+a) (m : ℕ) :
    reads (nome N x) (thermalSeries neg pos m) (thermal a m x) := by
  have t := (reads.const (nome N x) (1/(m.factorial:ℂ))).mul
    (((reads.const _ ((-1:ℂ)^m)).mul (neg.side_reads hn hx m)).add (pos.side_reads hn hx m))
  unfold thermal paired
  rw [l,r] at t
  unfold thermalSeries
  convert t using 1
  push_cast
  ring

#print axioms thermal_reads
end MonsterRoute.Heat
