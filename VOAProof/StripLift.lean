import HorizontalLattice
import TorsionSections
import DiskTail
import LambertLines

/-! The sum on any positive horizontal line, in a common coordinate
exp(2πiτ/p). Integer lifts allow us to use the same lemma for both signs. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex
variable {p : ℕ} [hp : Fact p.Prime]

theorem phase_norm (v : ZMod p) : ‖ZMod.stdAddChar v‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

theorem strip_geom {y : ℂ} (hy : y ∈ upper) :
    stripSum y / normalizer = geom (exp (2*Real.pi*I*y)) := by
  have h := nome_mem (p := 1) (by decide) hy
  have lt : ‖exp (2*Real.pi*I*y)‖ < 1 := by simpa [nome] using h
  have nz : (2*(Real.pi:ℂ)*I)^2 ≠ 0 := by
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  rw [strip_exp hy, (geom_sum lt).tsum_eq, normalizer, mul_div_cancel_left₀ _ nz]

theorem strip_lift {z : ℂ} (hz : z ∈ upper) {k : ℕ} (hk : 0 < k) (n : ℤ) :
    stripSum (((k:ℂ)*z+n)/p) / normalizer =
      geom (ZMod.stdAddChar (n : ZMod p) * nome p z ^ k) := by
  have pos := hp.out.pos
  change 0 < z.im at hz
  have hy : ((k:ℂ)*z+n)/p ∈ upper := by
    change 0 < Complex.im _
    simp [div_im, mul_im, normSq_apply]
    positivity
  rw [strip_geom hy, ZMod.stdAddChar_coe, nome, ← exp_nat_mul, ← exp_add]
  congr 2
  ring

#print axioms strip_geom
#print axioms strip_lift
end MonsterRoute.Torsion
