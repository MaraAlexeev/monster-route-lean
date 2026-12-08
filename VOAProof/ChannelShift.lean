import ChannelResidue

/-! One exponent per fractional coset suffices for analytic matching. -/
noncomputable section
namespace MonsterRoute.Channels
open Complex
private theorem translate {s : ℤ → ℂ} {z y : ℂ} (nz : z ≠ 0)
    (h : HasSum (fun n => s n * z^n) y) (a : ℤ) :
    HasSum (fun n => s (n-a) * z^n) (z^a * y) := by
  have t := (Equiv.subRight a).hasSum_iff.mpr (h.mul_left (z^a))
  refine t.congr_fun fun n => ?_
  change s (n-a) * z^n = z^a * (s (n-a) * z^(n-a))
  rw [zpow_sub₀ nz]
  field_simp

private theorem power (p : ℂ) (a : ℤ) {z : ℂ} (nz : z ≠ 0) (y : ℂ) :
    z^a * (z^p * y) = z^(p+(a:ℂ)) * y := by
  rw [cpow_add _ _ nz,cpow_intCast]
  ring

theorem Matches.translate_by {p : ℂ} {s t d : ℤ → ℂ} (m : Matches p s t d) (a : ℤ) :
    Matches (p+(a:ℂ)) (fun n => s (n-a)) (fun n => t (n-a)) d := by
  obtain ⟨u,v,F,g,h,b,c⟩ := m
  refine ⟨fun z n l => (translate n (u z n l).hasSum a).summable,v,
    fun z => z^a * F z,?_,?_,?_,?_⟩
  · intro z hz
    have nz : z ≠ 0 := by rintro rfl; norm_num [slit] at hz
    exact ((show DifferentiableAt ℂ (fun w : ℂ => w^a) z by fun_prop (disch:=simp [nz]))).mul (g z hz)
  · intro z l
    exact translate (by rintro rfl;simp at l;linarith) (h z l) a
  · intro x l r
    dsimp only
    rw [b x l r,power _ _ (by exact_mod_cast (show x ≠ 0 by linarith))]
  · intro x l r
    have n : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have t := translate n (u x n (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < x)];exact r)).hasSum a
    exact t.tsum_eq.trans ((congrArg ((x:ℂ)^a * ·) (c x l r)).trans (power _ _ n _))

#print axioms Matches.translate_by
end MonsterRoute.Channels
