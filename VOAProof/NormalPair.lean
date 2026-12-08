import MixedMoments
import Mathlib.Tactic.Algebra.Basic

/-! Normal ordering on the vacuum and quadratic polynomials.
Only seven possible summands can contribute in these three modes. -/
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
local notation "r₀" => rank leech

def bosonPair (a b : J) (t : ℤ) : Module.End ℂ P :=
  nprod (currentN_isField r₀ 1 a) (currentN_isField r₀ 1 b) t

theorem qp_coe (a b : J) :
    (qP a b : LatModuleGen leech) = neutralMap (osc 1 a * osc 1 b) :=
  quadSt_eq leech leech_even leech_posDef a b

theorem qp_on (a b : J) (t : ℤ) (p : P) :
    leechVOA.smul (qP a b) (-t-1) (neutralMap p) = neutralMap (bosonPair a b t p) := by
  change mode (YfullGen leech leech_even leech_posDef
    (quadSt leech leech_even leech_posDef a b)) (-t-1) (mkEα leech 0 p) = _
  rw [← AutZeroTw.quadState_eq_quadSt,YfullGen_quadState,mode_apply,
    show -(-t-1)-1=t by ring,nprod_alphaLatGen_tmul₂]
  simp only [chargeCoord_zero,zero_smul,zero_mul,ite_self,add_zero]
  rfl

def low (p : P) : Prop := ∀ (a : J) (m : ℕ), 0 < m → pderiv (m,a) p = 0

private theorem current_on {p : P} (h : low p) (a : J) (m : ℤ) :
    currentN r₀ 1 a m p =
      if 0 ≤ m then osc (m.toNat+1) a * p
      else if m = -2 then pderiv (0,a) p else 0 := by
  rw [currentN_apply]
  split_ifs with hm e
  · rw [oscN_neg _ _ _ (by omega),mulXN_apply,show -(-m-1)-1=m by ring]
    rfl
  · subst m
    rw [oscN_pos _ _ _ (by decide),LinearMap.smul_apply,LinearMap.smul_apply,pderivLMN_apply]
    norm_num
  · by_cases z : m = -1
    · subst m; norm_num [oscN_zero]
    rw [oscN_pos _ _ _ (by omega),LinearMap.smul_apply,LinearMap.smul_apply,pderivLMN_apply,
      h _ _ (by omega),smul_zero,smul_zero]

private theorem create (a : J) (m : ℤ) (p : P) (h : 0 ≤ m) :
    currentN r₀ 1 a m p = osc (m.toNat+1) a * p := by
  rw [currentN_apply,oscN_neg _ _ _ (by omega),mulXN_apply,show -(-m-1)-1=m by ring]
  rfl

private def term (a b : J) (p : P) (t m : ℤ) : P :=
  if 0 ≤ m then osc (m.toNat+1) a *
    (if 0 ≤ t-m then osc ((t-m).toNat+1) b * p
      else if t-m = -2 then pderiv (0,b) p else 0)
  else osc ((t-m).toNat+1) b * (if m = -2 then pderiv (0,a) p else 0)

private theorem window (a b : J) {p : P} (h : low p) (t : ℤ) (ht : 0 ≤ t) (le : t ≤ 2) :
    bosonPair a b t p = ∑ m ∈ ({-2, -1, 0, 1, 2, 3, 4} : Finset ℤ), term a b p t m := by
  have eq (m : ℤ) :
      normalOrdered (currentN r₀ 1 a) (currentN r₀ 1 b) m (t-m) p = term a b p t m := by
    by_cases v : 0 ≤ m
    · rw [normalOrdered,ite_eq_left v,Module.End.mul_apply,current_on h,create _ _ _ v,
        term,ite_eq_left v]
    rw [normalOrdered,ite_eq_right v,Module.End.mul_apply,current_on h,ite_eq_right v,
      create _ _ _ (by omega),term,ite_eq_right v]
  simp only [bosonPair,nprod_apply,eq]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  change term a b p t m ≠ 0 at hm
  change m ∈ ({-2,-1,0,1,2,3,4} : Finset ℤ)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_contra bad
  unfold term at hm
  split_ifs at hm <;> first | omega | exact hm (mul_zero _)

def creationPair (a b : J) : ℤ → P
  | 0 => osc 1 a * osc 1 b
  | 1 => osc 1 a * osc 2 b + osc 2 a * osc 1 b
  | 2 => osc 1 a * osc 3 b + osc 2 a * osc 2 b + osc 3 a * osc 1 b
  | _ => 0

theorem boson_pair (a b : J) {p : P} (h : low p) (t : ℤ) (ht : 0 ≤ t) (le : t ≤ 2) :
    bosonPair a b t p = creationPair a b t * p +
      osc (t.toNat+3) a * pderiv (0,b) p + osc (t.toNat+3) b * pderiv (0,a) p := by
  rw [window a b h t ht le]
  interval_cases t <;> norm_num [Finset.sum_insert,term,creationPair] <;> ring

#print axioms qp_on
#print axioms boson_pair
end MonsterRoute.Canonical.ZhuTest
