import InitialRatio

/-! Recover a normalized character through degree m from a cross
identity through degree m plus the order of its denominator. -/
noncomputable section
namespace MonsterRoute.Heat
open Finset PowerSeries
set_option maxHeartbeats 950000

theorem leading_pair {a b : Series} {k n : ℕ} (ha : ∀ i < k, coeff i a = 0)
    (hb : ∀ j < n, coeff j b = 0) :
    coeff (k+n) (a*b) = coeff k a * coeff n b := by
  rw [coeff_mul,sum_eq_single (k,n)]
  · rintro ⟨i,j⟩ h ne
    have e : i+j = k+n := mem_antidiagonal.mp h
    rcases lt_or_ge i k with t|t
    · exact mul_eq_zero_of_left (ha i t) _
    have l : j < n := by
      by_contra bad
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_right _ (hb j l)
  · simp

def spectrumThrough (N : ℕ) (h : ℂ) (m : ℕ) (v z : Series) : Prop :=
  ∀ i ≤ m, coeff i z = (h+(i:ℂ)/N) * coeff i v

theorem no_difference {N m : ℕ} (pos : 0 < N) {h : ℂ} {d c v z : Series}
    (dn : d ≠ 0) (low : ∀ i < initial d, coeff i c = 0)
    (lead : coeff (initial d) c = coeff (initial d) d * h)
    (zero : coeff 0 v = 0) (spec : spectrumThrough N h m v z)
    (eq : d*z-c*v ∈ through (initial d+m)) : coeff m v = 0 := by
  rw [through,Ideal.mem_span_singleton,X_pow_dvd_iff] at eq
  suffices ∀ n ≤ m, coeff n v = 0 from this m le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro le
    by_cases t : n = 0
    · rwa [t]
    have a (i) (lt : i < n) := ih i lt (by omega)
    have b (i) (lt : i < n) : coeff i z = 0 := by rw [spec i (by omega),a i lt,mul_zero]
    have e := eq (initial d+n) (by omega)
    rw [map_sub,leading_pair (k := initial d) (coeff_of_lt_order_toNat (φ := d)) b,
      leading_pair low a,lead,spec n le] at e
    have nz : coeff (initial d) d * ((n:ℂ)/N) ≠ 0 :=
      mul_ne_zero (coeff_order dn) (div_ne_zero (by exact_mod_cast t) (by exact_mod_cast pos.ne'))
    apply (mul_eq_zero.mp (show coeff (initial d) d * ((n:ℂ)/N) * coeff n v = 0 from ?_)).resolve_left nz
    rw [← e]
    ring

theorem recover_level {N m : ℕ} (pos : 0 < N) {h : ℂ} {d c v z w u : Series}
    (dn : d ≠ 0) (unit : constantCoeff v ≠ 0) (cross : d*z = c*v)
    (spec : spectrumThrough N h m v z) (approx : spectrumThrough N h m w u)
    (eq : d*u-c*w ∈ through (initial d+m)) :
    coeff m w = (coeff 0 w / coeff 0 v) * coeff m v := by
  obtain ⟨f,rfl,hf⟩ := divide_cross unit cross
  have low (i) (lt : i < initial d) : coeff i (d*f) = 0 := by
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨a,b⟩ t
    have e : a+b = i := mem_antidiagonal.mp t
    exact mul_eq_zero_of_left (coeff_of_lt_order_toNat (φ := d) a (show a < initial d by omega)) _
  have lead : coeff (initial d) (d*f) = coeff (initial d) d * h := by
    rw [first_mul,hf,← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,
      spec 0 (Nat.zero_le m)]
    rw [← coeff_zero_eq_constantCoeff_apply] at unit
    rw [Nat.cast_zero,zero_div,add_zero,mul_div_cancel_right₀ _ unit]
  let b := coeff 0 w / coeff 0 v
  have t : coeff m (w-C b*v) = 0 := by
    apply no_difference pos dn low lead (z := u-C b*z)
    · rw [← coeff_zero_eq_constantCoeff_apply] at unit
      rw [map_sub,coeff_C_mul,show b = coeff 0 w / coeff 0 v from rfl,div_mul_cancel₀ _ unit,sub_self]
    · intro i le
      rw [map_sub,map_sub,coeff_C_mul,coeff_C_mul,spec i le,approx i le]
      ring
    · rwa [show d*(u-C b*z)-d*f*(w-C b*v) = d*u-d*f*w-C b*(d*z-d*f*v) by ring,
        cross,sub_self,mul_zero,sub_zero]
  rwa [map_sub,coeff_C_mul,sub_eq_zero] at t

#print axioms recover_level
end MonsterRoute.Heat
