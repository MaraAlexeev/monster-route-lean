import RaisePolynomial
import QuadraticPolynomial
import ShellPolynomial
import ShellRelation

/-! Compare both sides in the neutral polynomial ring. After the
operator identities there are just three commutative algebra checks. -/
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

local notation "W" => leechVOAPlus
local notation "w" => leechVOAPlus.conformalVector
local notation "s" => contraction

private def diffPoly (n : ℕ) : P :=
  quadraticPolynomial n - (1/12 : ℂ) • raiseOp (n-2) ((1/2 : ℂ) • s 1 1) -
    (299 : ℂ) • shellPolynomial n

private theorem diff_eq (S : System leech) (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    (difference S n : LatModuleGen leech) = neutralMap (diffPoly n) := by
  have e : (leechVOAPlus.smul w (3-n) w : LatModuleGen leech) =
      neutralMap (raiseOp (n-2) ((1/2 : ℂ) • s 1 1)) := by
    rw [show (3 : ℤ)-n = -((n-2 : ℕ) : ℤ)+1 by omega]
    change leechVOA.L _ (w : LatModuleGen leech) = _
    rw [omega_neutral,raise_neutral]
  simp only [difference,diffPoly,Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,
    quadratic_polynomial n lo hi,shell_polynomial S n lo hi,e]

private theorem coe_L (m : ℤ) (x : VPlus) :
    (leechVOAPlus.L m x : LatModuleGen leech) = leechVOA.L m x := rfl

private theorem move (m : ℕ) (p : P) :
    leechVOA.L (-(m : ℤ)) (neutralMap p) = neutralMap (raiseOp m p) := raise_neutral m p

private theorem twenty_five (p : P) : 25 * p = (25 : ℂ) • p := by algebra with ℂ

private theorem order_pair (r t : ℕ) (_h : t < r) : s r t = s t r := contraction_comm r t

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem shell_equations (S : System leech) : ShellEquations S := by
  intro n lo hi
  apply Subtype.ext
  rw [shell_polynomial S n lo hi]
  have m1 : ∀ p, leechVOA.L (-1) (neutralMap p) = neutralMap (raiseOp 1 p) := move 1
  have m2 : ∀ p, leechVOA.L (-2) (neutralMap p) = neutralMap (raiseOp 2 p) := move 2
  have m3 : ∀ p, leechVOA.L (-3) (neutralMap p) = neutralMap (raiseOp 3 p) := move 3
  have m4 : ∀ p, leechVOA.L (-4) (neutralMap p) = neutralMap (raiseOp 4 p) := move 4
  interval_cases n <;>
    simp only [remainder,descendant,Submodule.coe_add,Submodule.coe_smul,coe_L,omega_neutral,
      diff_eq S 4 (by decide) (by decide),diff_eq S 5 (by decide) (by decide),
      diff_eq S 6 (by decide) (by decide),m1,m2,m3,m4,
      ← map_smul neutralMap,← map_add neutralMap] <;>
    apply congrArg neutralMap
  all_goals
    simp (disch := decide) only [diffPoly,shellPolynomial,quadraticPolynomial,
      Nat.reduceSub,Nat.reduceAdd,twenty_five,pow_two,map_add,map_sub,map_smul,map_zero,
      raise_product,raise_single,raise_one_1,raise_one_2,raise_one_3,raise_one_4,
      mul_zero,add_zero,mul_smul_comm,smul_mul_assoc,order_pair]
    algebra with ℂ

#print axioms shell_equations
end MonsterRoute.Canonical.ZhuTest
