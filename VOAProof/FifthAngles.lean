import SignedLines
import PeriodSearch

/-! Compute the signed count using integer sums of primitive roots. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine Kissing ZhuTest
open VOA.AffineGeneral.LatticeLie Module Fractional Products
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "Λ" => leech.carrier
variable {N : ℕ} {g : Aut leechVOA}

open PeriodSearch

theorem doubled_five (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    {r : Axis → ℕ} (eq : angles r = pieces N ds) (k : ℕ) :
    (twice ds k 5 : ℂ) = 2^5 * angleTrace N r k 1 5 := by
  let x (i) := (Fractional.root N ^ r i)^k
  have nz (i) : x i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ((primitive pn).ne_zero pn.ne'))
  have a (j : ℕ) : ∑ i, x i ^ j = (powerSum ds (k*j) : ℂ) := by
    simp only [x,← pow_mul (Fractional.root N ^ _)]
    exact sum_angles pn (primitive pn) _ div eq
  have b (j : ℕ) : ∑ i, (x i)⁻¹ ^ j = (powerSum ds (k*j) : ℂ) := by
    have t := sum_angles pn (primitive pn).inv (k*j) div eq
    simp only [x,inv_pow,← pow_mul (Fractional.root N ^ _)] at *
    exact t
  have a1 : ∑ i, x i = (powerSum ds k : ℂ) := by simpa using a 1
  have b1 : ∑ i, (x i)⁻¹ = (powerSum ds k : ℂ) := by simpa using b 1
  have e (i) : 2^5 * ((1:ℂ)/2 * (x i + (x i)⁻¹))^5 =
      x i ^ 5 + (x i)⁻¹ ^ 5 + 5*(x i ^ 3 + (x i)⁻¹ ^ 3) + 10*(x i + (x i)⁻¹) := by
    field_simp [nz i]
    ring
  rw [angleTrace,Int.cast_one,Finset.mul_sum]
  change _ = ∑ i, 2^5 * ((1:ℂ)/2 * (x i + (x i)⁻¹))^5
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,a,b,a1,b1]
  norm_num [twice]
  ring

theorem odd_eq (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    {r : Axis → ℕ} (eq : angles r = pieces N ds) (k : ℕ) :
    (oddScore ds k : ℂ) = 32 * signedMoment (angleTrace N r k 1) := by
  have e (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 4) :
      (twice ds k j : ℂ) = 2^j * angleTrace N r k 1 j := by
    rw [twice,ite_eq_right (by omega)]
    exact doubled_eq pn div eq k 1 j lo hi
  simp only [oddScore,signedMoment,numerator,fifth]
  push_cast
  rw [doubled_five pn div eq,e 4 (by decide) (by decide),e 3 (by decide) (by decide),
    e 2 (by decide) (by decide),e 1 (by decide) (by decide)]
  ring

#print axioms odd_eq
end MonsterRoute.Canonical.Quartic
