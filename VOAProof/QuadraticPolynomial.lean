import NormalPair

/-! Summing the contractions of the 24 by 24 quadratic pairs. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster GriessDictionary SigmaTop
open VOA.IntegralLattice HeisenbergN Kissing
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
local notation "J" => Fin (rank leech)
local notation "P" => FockN (rank leech)

open MvPolynomial
local notation "s" => contraction

def quadraticPolynomial : ℕ → P
  | 4 => 25 * s 1 3 + (1/2 : ℂ) • (s 1 1)^2
  | 5 => 25 * s 1 4 + s 1 1 * s 1 2
  | 6 => 25 * s 1 5 + s 1 1 * s 1 3 + (1/2 : ℂ) • (s 1 2)^2
  | _ => 0

private theorem low_pair (a b : J) : low (osc 1 a * osc 1 b) := by
  intro c m pos
  simp [osc,Derivation.leibniz,pderiv_X,show 0 ≠ m by omega]

private theorem pair_action (a b : J) (t : ℤ) (ht : 0 ≤ t) (le : t ≤ 2) :
    bosonPair a b t (osc 1 a * osc 1 b) =
      creationPair a b t * (osc 1 a * osc 1 b) +
      osc 1 a * osc (t.toNat+3) a + osc 1 b * osc (t.toNat+3) b +
      (if a = b then 2 * (osc 1 a * osc (t.toNat+3) a) else 0) := by
  rw [boson_pair a b (low_pair a b) t ht le]
  by_cases h : a = b
  · subst b; simp [osc,Derivation.leibniz,pderiv_X]; ring
  simp [osc,Derivation.leibniz,pderiv_X,h,Ne.symm h]
  ring

private theorem sum_action (t : ℤ) (ht : 0 ≤ t) (le : t ≤ 2) :
    (∑ a, ∑ b, bosonPair a b t (osc 1 a * osc 1 b)) =
      (∑ a, ∑ b, creationPair a b t * (osc 1 a * osc 1 b)) + 50 * s 1 (t.toNat+3) := by
  simp only [fun a b => pair_action a b t ht le,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,leech_rank,nsmul_eq_mul,← Finset.mul_sum,contraction]
  norm_num
  ring

private theorem separate (i k : ℕ) :
    (∑ a, ∑ b, osc i a * osc k b * (osc 1 a * osc 1 b)) = s 1 i * s 1 k := by
  unfold contraction
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem quadratic_polynomial (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    (quadraticSum n : LatModuleGen leech) = neutralMap (quadraticPolynomial n) := by
  have e (a b : J) :
      (leechVOAPlus.smul (qP a b) (3-n) (qP a b) : LatModuleGen leech) =
        neutralMap (bosonPair a b (n-4) (osc 1 a * osc 1 b)) := by
    change leechVOA.smul (qP a b) (3-n) (qP a b) = _
    rw [show (3 : ℤ)-n = -(n-4)-1 by ring]
    exact (congrArg (leechVOA.smul (qP a b) _) (qp_coe a b)).trans (qp_on a b _ _)
  simp only [quadraticSum,Submodule.coe_smul,Submodule.coe_sum,e,← map_sum,← map_smul]
  apply congrArg neutralMap
  rw [sum_action _ (by omega) (by omega)]
  interval_cases n <;> norm_num [quadraticPolynomial,creationPair,add_mul,
    Finset.sum_add_distrib,separate] <;> algebra with ℂ

#print axioms quadratic_polynomial
end MonsterRoute.Canonical.ZhuTest
