import SplitFourier
import WeightTwoPeriod

/-! Pair the split characters with a weight-two array. In the intended
application P a b is the normalized Weierstrass function at the r-fold
multiple of the torsion section (a,b), with the zero section omitted
by setting its entry to zero. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Finset
variable {p : ℕ} [Fact p.Prime]

abbrev ArrayFn (p : ℕ) := ℂ → ZMod p → ZMod p → ℂ

structure SplitLaw (C : ArrayFn p) : Prop where
  hol : ∀ a j, DifferentiableOn ℂ (fun z => C z a j) upper
  S : ∀ z ∈ upper, C (-z⁻¹) = splitS (C z)
  T : ∀ z ∈ upper, C (z+1) = splitT (C z)

structure WeightTwo (P : ArrayFn p) : Prop where
  hol : ∀ a b, DifferentiableOn ℂ (fun z => P z a b) upper
  S : ∀ z ∈ upper, ∀ a b, P (-z⁻¹) a b = z^2 * P z b (-a)
  T : ∀ z ∈ upper, ∀ a b, P (z+1) a b = P z a (b+a)

def pairing (C P : ArrayFn p) (z : ℂ) : ℂ :=
  ∑ a, ∑ b, traceRow (C z) a b * P z a b

variable {C P : ArrayFn p}

theorem pairing_hol (c : SplitLaw C) (w : WeightTwo P) :
    DifferentiableOn ℂ (pairing C P) upper := by
  unfold pairing traceRow
  apply DifferentiableOn.fun_sum
  intro a _
  apply DifferentiableOn.fun_sum
  intro b _
  refine DifferentiableOn.mul ?_ (w.hol a b)
  apply DifferentiableOn.fun_sum
  intro j _
  exact (differentiableOn_const _).mul (c.hol a j)

theorem pairing_S (c : SplitLaw C) (w : WeightTwo P) (z : ℂ) (hz : z ∈ upper) :
    pairing C P (-z⁻¹) = z^2 * pairing C P z := by
  simp only [pairing, c.S z hz, row_S, w.S z hz, mul_left_comm _ (z^2), ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)

theorem pairing_T (c : SplitLaw C) (w : WeightTwo P) (z : ℂ) (hz : z ∈ upper) :
    pairing C P (z+1) = pairing C P z := by
  simp only [pairing, c.T z hz, row_T, w.T z hz]
  refine sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem pairing_period (c : SplitLaw C) (w : WeightTwo P) {z : ℂ} (hz : z ∈ upper) :
    (∫ x : ℝ in 0..1, pairing C P (z+x)) = 0 :=
  zero_period (pairing_hol c w) (pairing_S c w) (pairing_T c w) hz

#print axioms pairing_hol
#print axioms pairing_S
#print axioms pairing_T
#print axioms pairing_period
end MonsterRoute.Torsion
