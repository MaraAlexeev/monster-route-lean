import ColdLimit

/-! A formal cross identity gives a numerical limit. The two
formal traces z and v need no convergence hypotheses. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset PowerSeries
set_option maxHeartbeats 850000

theorem low_product {d : Series} (f : Series) (j : ℕ) (lt : j < initial d) :
    coeff j (d*f) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ h
  have eq : a+b = j := mem_antidiagonal.mp h
  exact mul_eq_zero_of_left (coeff_of_lt_order_toNat (φ := d) a
    (show a < initial d by omega)) _

theorem ratio_limit {ι : Type} {l : Filter ι} {q : ι → ℂ} (zero : Tendsto q l (𝓝 0))
    (nz : ∀ i, q i ≠ 0) {r : ℂ} (rn : r ≠ 0) {d c z v : Series}
    (dn : d ≠ 0) (unit : constantCoeff v ≠ 0) (cross : d*z = c*v)
    {a b : ℂ} (rd : reads r d a) (rc : reads r c b)
    {D C : ι → ℂ} (dr : ∀ i, reads (q i) d (D i)) (cr : ∀ i, reads (q i) c (C i))
    {u w : ι → ℂ} (wn : ∀ i, w i ≠ 0) (eq : ∀ i, D i * u i = C i * w i) :
    Tendsto (fun i => u i / w i) l (𝓝 (constantCoeff z / constantCoeff v)) := by
  have lo : ∀ j < initial d, coeff j c = 0 := by
    obtain ⟨f,rfl,_⟩ := divide_cross unit cross
    exact low_product f
  have t := leading_limit zero nz rn rd dr (k := initial d) (coeff_of_lt_order_toNat (φ := d))
  have s := leading_limit zero nz rn rc cr lo
  have ne : coeff (initial d) d ≠ 0 := coeff_order dn
  rw [← read_cross dn unit cross]
  apply (s.div t ne).congr'
  filter_upwards [t.eventually_ne ne] with i h
  have den : D i ≠ 0 := fun e => h (by rw [e,zero_div])
  change (C i / q i ^ initial d) / (D i / q i ^ initial d) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (nz i))]
  apply (div_eq_div_iff den (wn i)).mpr
  rw [← eq,mul_comm]

#print axioms ratio_limit
end MonsterRoute.Heat
