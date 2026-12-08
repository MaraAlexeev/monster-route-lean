import WeightTwoPeriod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Algebra

/-! Extracting coefficients on one horizontal line. Convergence of
series in C(ℝ, ℂ) means locally uniform convergence. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex

def mean : C(ℝ, ℂ) →L[ℂ] ℂ where
  toFun f := ∫ x : ℝ in 0..1, f x
  map_add' f g := intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
    (g.continuous.intervalIntegrable _ _)
  map_smul' c f := intervalIntegral.integral_const_mul c f
  cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (f : C(ℝ, ℂ)) t => f t) (by exact continuous_eval) 0 1

def freq (k : ℤ) := 2 * Real.pi * I * (k : ℂ)

def wave (p : ℕ) (k : ℤ) : C(ℝ, ℂ) :=
  ⟨fun x => exp (freq k * (I / p + (x : ℂ))), by fun_prop⟩

theorem wave_add (p : ℕ) (i j : ℤ) :
    wave p (i+j) = wave p i * wave p j := by
  ext x
  simp only [wave, ContinuousMap.coe_mk, ContinuousMap.mul_apply, freq, Int.cast_add,
    mul_add, add_mul, exp_add]
  ring

theorem mean_wave (p : ℕ) (k : ℤ) :
    mean (wave p k) = if k = 0 then 1 else 0 := by
  change (∫ x : ℝ in 0..1, exp (freq k * (I / p + (x : ℂ)))) = _
  by_cases hk : k = 0
  · simp [hk,freq]
  rw [ite_eq_right hk]
  have ne : freq k ≠ 0 := by
    unfold freq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hk)
  let G (z : ℂ) := exp (freq k * (I / p + z)) / freq k
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => G t)
      (exp (freq k * (I / p + (x : ℂ)))) x := by
    have der := ((((hasDerivAt_id' (x : ℂ)).const_add (I / p)).const_mul
      (freq k)).cexp.div_const (freq k))
    rw [mul_one, mul_div_cancel_right₀ _ ne] at der
    exact der.comp_ofReal
  have cont : Continuous (fun x : ℝ => exp (freq k * (I / p + (x : ℂ)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (cont.intervalIntegrable 0 1)]
  have he : exp (freq k) = 1 := by
    rw [freq, mul_comm _ (k : ℂ), exp_int_mul, exp_two_pi_mul_I, one_zpow]
  simp only [G, ofReal_one, ofReal_zero, add_zero]
  rw [mul_add, mul_one, exp_add, he, mul_one, sub_self]

theorem mean_series {p : ℕ} {c : ℤ → ℂ} {F : C(ℝ, ℂ)}
    (h : HasSum (fun i => c i • wave p i) F) (k : ℤ) :
    mean (F * wave p k) = c (-k) := by
  have ht := (h.mul_right (wave p k)).mapL mean
  simp only [smul_mul_assoc, ← wave_add, map_smul, mean_wave, smul_eq_mul,
    add_eq_zero_iff_eq_neg, mul_ite, mul_one, mul_zero] at ht
  refine ht.unique ?_
  simpa +contextual using hasSum_ite_eq (-k) (c (-k))

/-- A remainder starting in degree N on the p-fold cover. -/
def Tail (p N : ℕ) (R : C(ℝ, ℂ)) : Prop :=
  ∃ v : ℕ → ℂ, HasSum (fun k => v k • wave p ((k+N : ℕ) : ℤ)) R

theorem mean_tail {p N : ℕ} {c : ℤ → ℂ} {F R : C(ℝ, ℂ)}
    (h : HasSum (fun i => c i • wave p i) F) (t : Tail p N R)
    (z : ∀ k : ℕ, N ≤ k → c (-(k : ℤ)) = 0) : mean (F * R) = 0 := by
  obtain ⟨v,hv⟩ := t
  have ht := (hv.mul_left F).mapL mean
  simp only [mul_smul_comm, map_smul, mean_series h,
    z _ (Nat.le_add_left N _), smul_zero] at ht
  exact ht.unique hasSum_zero

def line (p : ℕ) (x : ℝ) : ℂ := I + (p : ℂ) * x

theorem line_mem (p : ℕ) (x : ℝ) : line p x ∈ upper := by simp [upper,line]

theorem mean_zero {p : ℕ} (hp : 0 < p) {D : ℂ → ℂ}
    (hol : DifferentiableOn ℂ D upper)
    (S : ∀ z ∈ upper, D (-z⁻¹) = z^2 * D z)
    (T : ∀ z ∈ upper, D (z+1) = D z)
    (F : C(ℝ, ℂ)) (onLine : ∀ x, F x = D (line p x)) : mean F = 0 := by
  obtain ⟨G,dG,per⟩ := periodic_primitive hol S T
  have step (n : ℕ) : G (I + n) = G I := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, per _ (by simp [upper]), ih]
  have der (x : ℝ) : HasDerivAt (fun t : ℝ => G (line p t)) (p * F x) x := by
    have h := (dG _ (line_mem p x)).comp (x : ℂ)
      (((hasDerivAt_id' (x : ℂ)).const_mul (p : ℂ)).const_add I)
    rw [mul_one] at h
    rw [onLine, mul_comm]
    exact h.comp_ofReal
  have cont := (continuous_const (y := (p : ℂ))).mul F.continuous
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => der x) (cont.intervalIntegrable 0 1)
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hp.ne')
  change (p : ℂ) * (∫ x : ℝ in 0..1, F x) = _
  rw [← intervalIntegral.integral_const_mul, eq]
  simp [line,step]

#print axioms mean_zero
#print axioms mean_tail

#print axioms wave_add
#print axioms mean_wave
#print axioms mean_series
end MonsterRoute.Torsion
