/-
Copyright (c) 2026 Leonardo Rastelli and Fedor Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LeanVOA-LICENSE.txt.
-/
import CodeBridge
import VOA.LatticesAndCodes.Codes.GolayEnumerator

/-! Adapted from LeanVOA v1.1, GolayEnumerator.lean. The calculation
here takes an arbitrary extremal code as input. This gives a dodecad
before any coordinate permutation or uniqueness has been established. -/
namespace MonsterRoute.Canonical.Kissing.Extremal
open Code MvPolynomial
variable {W : Code 2 24} (hC : Extremal W)
include hC

theorem weightCount_of_not_dvd {i : ℕ} (h : ¬ (4 ∣ i)) : W.weightCount i = 0 := by
  classical
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hwc
  exact h (hwc ▸ hC.even c (mem_toFinset.1 hc))

theorem weightCount_four : W.weightCount 4 = 0 := by
  classical
  rw [weightCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hwc
  have hcC : c ∈ W := mem_toFinset.1 hc
  have hne : c ≠ 0 := by
    intro h
    rw [h, weight_zero] at hwc
    exact absurd hwc (by norm_num)
  have := hC.minimum c hcC hne
  rw [hwc] at this
  omega

theorem one_mem : (1 : Fin 24 → ZMod 2) ∈ W :=
  one_mem_of_isSelfDual_of_isEven hC.dual hC.even.isEven


theorem weightCount_twentyfour : W.weightCount 24 = 1 := by
  have := weightCount_compl (one_mem hC) (i := 0) (by norm_num)
  simpa [(Code.weightCount_zero W)] using this

theorem weightCount_sixteen : W.weightCount 16 = W.weightCount 8 := by
  have := weightCount_compl (one_mem hC) (i := 8) (by norm_num)
  simpa using this

theorem weightCount_twenty : W.weightCount 20 = 0 := by
  have := weightCount_compl (one_mem hC) (i := 4) (by norm_num)
  rw [show (24 : ℕ) - 4 = 20 from rfl, (weightCount_four hC)] at this
  exact this

/-! ### The enumerator, in terms of the one remaining unknown -/

theorem enum_eval (f : Fin 2 → ℂ) :
    eval f W.hammingEnumerator
      = f 0 ^ 24 + (W.weightCount 8 : ℂ) * (f 0 ^ 16 * f 1 ^ 8)
        + (W.weightCount 12 : ℂ) * (f 0 ^ 12 * f 1 ^ 12)
        + (W.weightCount 8 : ℂ) * (f 0 ^ 8 * f 1 ^ 16) + f 1 ^ 24 := by
  have hnd : ∀ i : ℕ, ¬ (4 ∣ i) → W.weightCount i = 0 := fun i h =>
    (weightCount_of_not_dvd hC) h
  rw [hammingEnumerator_eq_sum_weightCount, map_sum]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    nsmul_eq_mul, Finset.sum_range_succ, Finset.sum_range_zero,
    (Code.weightCount_zero W), (weightCount_four hC), (weightCount_sixteen hC),
    (weightCount_twenty hC), (weightCount_twentyfour hC),
    hnd 1 (by norm_num), hnd 2 (by norm_num), hnd 3 (by norm_num), hnd 5 (by norm_num),
    hnd 6 (by norm_num), hnd 7 (by norm_num), hnd 9 (by norm_num), hnd 10 (by norm_num),
    hnd 11 (by norm_num), hnd 13 (by norm_num), hnd 14 (by norm_num), hnd 15 (by norm_num),
    hnd 17 (by norm_num), hnd 18 (by norm_num), hnd 19 (by norm_num), hnd 21 (by norm_num),
    hnd 22 (by norm_num), hnd 23 (by norm_num)]
  simp only [map_natCast, zero_add]
  push_cast
  ring

/-! ### The two equations -/

theorem card : W.toFinset.card = 4096 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have r := hC.dual.two_mul_rank
  rw [card_toFinset, show W.rank = 12 by omega]
  norm_num

theorem count_eq :
    (2 : ℂ) * (W.weightCount 8 : ℂ) + (W.weightCount 12 : ℂ) = 4094 := by
  have h := hammingEnumerator_eval_one W
  rw [(enum_eval hC), (card hC)] at h
  norm_num at h
  linear_combination h

theorem macWilliams_eq :
    (4096 : ℂ) * (1 + (W.weightCount 8 : ℂ) * 2 ^ 8 + (W.weightCount 12 : ℂ) * 2 ^ 12
        + (W.weightCount 8 : ℂ) * 2 ^ 16 + 2 ^ 24)
      = 3 ^ 24 + (W.weightCount 8 : ℂ) * 3 ^ 16 + (W.weightCount 12 : ℂ) * 3 ^ 12
        + (W.weightCount 8 : ℂ) * 3 ^ 8 + 1 := by
  have h := macWilliams_eval W 1 2
  rw [show W.dual = W from hC.dual, (card hC)] at h
  rw [(enum_eval hC), (enum_eval hC)] at h
  norm_num at h
  linear_combination h

/-! ### The weight distribution -/


theorem weightCount_eight : W.weightCount 8 = 759 := by
  have hc := (count_eq hC)
  have hm := (macWilliams_eq hC)
  have h : (W.weightCount 8 : ℂ) = 759 := by
    linear_combination (-16245775 / 193939200 : ℂ) * hc + (1 / 193939200 : ℂ) * hm
  exact_mod_cast h

theorem weightCount_twelve : W.weightCount 12 = 2576 := by
  have hc := (count_eq hC)
  rw [(weightCount_eight hC)] at hc
  have h : (W.weightCount 12 : ℂ) = 2576 := by linear_combination hc
  exact_mod_cast h


theorem dodecad : ∃ x ∈ W, weight x = 12 := by
  have t := weightCount_twelve hC
  rw [weightCount] at t
  obtain ⟨x,h⟩ := Finset.card_pos.mp (t.symm ▸ (by decide : 0 < 2576))
  exact ⟨x,mem_toFinset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

#print axioms dodecad
end MonsterRoute.Canonical.Kissing.Extremal
