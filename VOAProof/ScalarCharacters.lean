import PrimeCharacterDepth
import DiskTail
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Complex.SummableUniformlyOn

/-! Scalar convergence of the ordinary dimension series suffices.
Holomorphy, convergence on the horizontal line as continuous functions,
and translation by one all follow directly. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Filter

def term (p : ℕ) (i : ℤ) (z : ℂ) := exp (freq i / p * z)

def scalar (p : ℕ) (d : ℤ → ℕ) (z : ℂ) :=
  ∑' i, (d i : ℂ) * term p i z

def Converges (p : ℕ) (d : ℤ → ℕ) :=
  ∀ z ∈ upper, Summable (fun i => (d i : ℂ) * term p i z)

variable {p : ℕ} {d : ℤ → ℕ}

theorem term_norm (p : ℕ) (i : ℤ) (z : ℂ) :
    ‖term p i z‖ = Real.exp (-(freq i / p).im * z.im) := by
  have e : (freq i / p).re = 0 := by simp [div_re,freq]
  rw [term,norm_exp,mul_re,e,zero_mul,zero_sub,neg_mul]

theorem scalar_hol (h : Converges p d) : DifferentiableOn ℂ (scalar p d) upper := by
  have hu : SummableLocallyUniformlyOn
      (fun i z => (d i : ℂ) * term p i z) upper := by
    apply SummableLocallyUniformlyOn_of_locally_bounded open_upper
    intro K sub kc
    rcases K.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 0, summable_zero, by simp⟩
    obtain ⟨w,hw,mn⟩ := kc.exists_isMinOn hn continuous_im.continuousOn
    obtain ⟨v,hv,mx⟩ := kc.exists_isMaxOn hn continuous_im.continuousOn
    refine ⟨_, (h w (sub hw)).norm.add (h v (sub hv)).norm, ?_⟩
    intro i z hz
    simp only [norm_mul,term_norm,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 0 (-(freq i / p).im) with pos | neg
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mx hz) pos))
    · exact le_add_of_le_of_nonneg
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mn hz) neg)) (Real.exp_pos _).le
  apply hu.differentiableOn open_upper
  intro i
  unfold term
  fun_prop

variable [hp : Fact p.Prime]

theorem scalar_T (a j : ZMod p) (grade : ∀ i, d i ≠ 0 → (i : ZMod p) = a*j) (z : ℂ) :
    scalar p d (z+1) = ZMod.stdAddChar (a*j) * scalar p d z := by
  unfold scalar
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases eq : d i = 0
  · simp [eq]
  rw [← grade i eq, ZMod.stdAddChar_coe, term, mul_add, mul_one, exp_add, term, freq]
  ring

theorem scalar_line (h : Converges p d) :
    ∃ f : C(ℝ, ℂ), (∀ x, f x = scalar p d (line p x)) ∧
      HasSum (fun i => (d i : ℂ) • wave p i) f := by
  have ct : Continuous (fun x => scalar p d (line p x)) :=
    (scalar_hol h).continuousOn.comp_continuous (by unfold line; fun_prop) (line_mem p)
  refine ⟨⟨_,ct⟩,fun _ => rfl,?_⟩
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have ev (i : ℤ) (x : ℝ) : wave p i x = term p i (line p x) := by
    change exp _ = exp _
    congr 1
    unfold line
    field_simp
  let v (i : ℤ) := (d i : ℂ) • wave p i
  have absSum : Summable (fun i => ‖v i 0‖) := by
    simpa only [v, ContinuousMap.smul_apply, smul_eq_mul, ev] using
      (h _ (line_mem p 0)).norm
  have hu := tendstoUniformly_tsum (f := fun i x => v i x) absSum (by
    intro i x
    simp only [v, ContinuousMap.smul_apply, norm_smul]
    rw [wave_norm p _ x])
  have eq : (fun x => ∑' i, v i x) = fun x => scalar p d (line p x) := by
    simp only [v, ContinuousMap.smul_apply, smul_eq_mul, ev, scalar]
  rw [eq] at hu
  change Tendsto (fun s : Finset ℤ => ∑ i ∈ s, v i) atTop (nhds (⟨_,ct⟩ : C(ℝ, ℂ)))
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  simpa only [ContinuousMap.sum_apply, ContinuousMap.coe_mk] using hu.tendstoLocallyUniformly

#print axioms scalar_hol
#print axioms scalar_T
#print axioms scalar_line
end MonsterRoute.Torsion
