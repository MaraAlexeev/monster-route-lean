import MixedMoments
import Mathlib.Tactic.Algebra.Basic

/-! The Newton recursion and three shell moments determine the
short-vector contribution in weights four through six. -/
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

local notation "s" => contraction

def shellPolynomial : ℕ → P
  | 4 => (1/18 : ℂ) • s 1 3 + (1/48 : ℂ) • s 2 2 + (1/312 : ℂ) • (s 1 1)^2
  | 5 => (1/24 : ℂ) • s 1 4 + (1/36 : ℂ) • s 2 3 + (1/156 : ℂ) • (s 1 1 * s 1 2)
  | 6 => (1/30 : ℂ) • s 1 5 + (1/48 : ℂ) • s 2 4 + (1/108 : ℂ) • s 3 3 +
      (1/234 : ℂ) • (s 1 1 * s 1 3) + (1/624 : ℂ) • (s 1 1 * s 2 2) +
      (1/312 : ℂ) • (s 1 2)^2 + (1/13104 : ℂ) • (s 1 1)^3
  | _ => 0

private theorem var_neg (x : leech.carrier) (m : ℕ) :
    vVar leech (-x) m = -vVar leech x m := by
  simp only [vVar,chargeCoord_neg,neg_smul,Finset.sum_neg_distrib]

private theorem even_four (x : leech.carrier) :
    evenSchur x 4 = (1/3 : ℂ) • (along x 1 * along x 3) +
      (1/8 : ℂ) • (along x 2 * along x 2) + (1/24 : ℂ) • (along x 1 ^ 3 * along x 1) := by
  norm_num [evenSchur,along,vSchur,Finset.sum_range_succ,var_neg]
  algebra with ℂ

private theorem even_five (x : leech.carrier) :
    evenSchur x 5 = (1/4 : ℂ) • (along x 1 * along x 4) +
      (1/6 : ℂ) • (along x 2 * along x 3) + (1/12 : ℂ) • (along x 1 ^ 3 * along x 2) := by
  norm_num [evenSchur,along,vSchur,Finset.sum_range_succ,var_neg]
  algebra with ℂ

set_option maxHeartbeats 6000000 in
private theorem even_six (x : leech.carrier) :
    evenSchur x 6 = (1/5 : ℂ) • (along x 1 * along x 5) +
      (1/8 : ℂ) • (along x 2 * along x 4) + (1/18 : ℂ) • (along x 3 * along x 3) +
      (1/18 : ℂ) • (along x 1 ^ 3 * along x 3) +
      (1/16 : ℂ) • (along x 1 ^ 2 * along x 2 ^ 2) + (1/720 : ℂ) • along x 1 ^ 6 := by
  norm_num [evenSchur,along,vSchur,Finset.sum_range_succ,var_neg]
  algebra with ℂ

theorem shell_polynomial (S : System leech) (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    (shellSum S n : LatModuleGen leech) = neutralMap (shellPolynomial n) := by
  rw [shell_expansion S n (by omega)]
  apply congrArg neutralMap
  interval_cases n <;>
    simp only [shellPolynomial,even_four,even_five,even_six,Finset.sum_add_distrib,
      ← Finset.smul_sum,mix_two,mix_four,mix_cube,mix_six] <;>
    algebra with ℂ

#print axioms shell_polynomial
end MonsterRoute.Canonical.ZhuTest
