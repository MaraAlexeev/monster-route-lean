import OrbitPairs
import ShellMoments

/-! Compare the 300 quadratic oscillators with the short exponential
states. The conformal line accounts for exactly one of the 300. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster MonsterAction GriessDictionary SigmaTop
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1200000
local notation "V" => VnatVOA
local notation "W" => leechVOAPlus
local notation "j" => inversionEmbedding
local notation "w" => leechVOAPlus.conformalVector

open Kissing VOA.IntegralLattice
local notation "I₀" => Fin (rank leech)

theorem leech_lines_exist : Nonempty (System leech) := by
  apply system_exists
  refine ⟨leech_rank,leech_even,leech_posDef,fun _ h => SigmaExist.form_ge_four h,?_⟩
  exact Leech.repCount_four

def quadraticSum (n : ℕ) : VPlus :=
  (1/2 : ℂ) • ∑ a : I₀, ∑ b : I₀, leechVOAPlus.smul (qP a b) (3-n) (qP a b)

def shortProduct (n : ℕ) (x : leech.carrier) : VPlus :=
  (2 * latticeCocycle leech x x)⁻¹ • leechVOAPlus.smul (frameX0P x) (3-n) (frameX0P x)

def shellSum (S : System leech) (n : ℕ) : VPlus :=
  (98280 : ℂ)⁻¹ • ∑ i, shortProduct n (S.v i)

def difference (S : System leech) (n : ℕ) : VPlus :=
  quadraticSum n - (1/12 : ℂ) • leechVOAPlus.smul w (3-n) w - (299 : ℂ) • shellSum S n

theorem w_sum : w = (1/2 : ℂ) • ∑ a, qP a a := by
  apply Subtype.ext
  rw [Submodule.coe_smul,Submodule.coe_sum,Finset.smul_sum]
  exact omega_sum leech leech_even leech_posDef

private theorem qw (a b : I₀) : plusForm (qP a b) w = if a = b then 1 else 0 := by
  rw [w_sum,map_smul,map_sum]
  simp only [plusForm_qP_qP,Finset.sum_add_distrib]
  by_cases h : a = b
  · subst b; norm_num
  have z (i : I₀) : ¬ (a = i ∧ b = i) := fun t => h (t.1.trans t.2.symm)
  simp [z,h]

private theorem ww : plusForm w w = 12 := by
  conv_lhs => arg 1; rw [w_sum]
  simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,qw,
    ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,leech_rank]
  norm_num

private theorem short_w {x : leech.carrier} (h : leech.form x x = 4) :
    plusForm (frameX0P x) w = 0 := by
  have nz : x ≠ 0 := by intro z; simp [z] at h
  rw [← natForm_untwisted,SimpleNat.natForm_symm,natForm_untwisted,w_sum]
  simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
    plusForm_qP_frameX0P _ _ nz,Finset.sum_const_zero,smul_zero]

variable [Fintype (Aut V)]

theorem difference_zero (S : System leech) (n : ℕ) :
    meanMap (inversionEmbedding.f (difference S n)) = 0 := by
  obtain ⟨A,B,t⟩ := mean_plus (3-n)
  have sh (x : leech.carrier) (hx : leech.form x x = 4) :
      meanMap (inversionEmbedding.f (shortProduct n x)) = A := by
    have nz : 2 * latticeCocycle leech x x ≠ 0 := mul_ne_zero (by norm_num)
      (left_ne_zero_of_mul (by rw [latticeCocycle_sq]; exact one_ne_zero))
    rw [shortProduct,map_smul,map_smul,t _ (frameX0P_mem_grading_two hx) _
      (frameX0P_mem_grading_two hx),short_w hx,zero_mul,zero_smul,add_zero,
      plusForm_frameX0P_frameX0P hx,ite_eq_left (Or.inl rfl),inv_smul_smul₀ nz]
  have pair (a b : I₀) :
      meanMap (inversionEmbedding.f (leechVOAPlus.smul (qP a b) (3-n) (qP a b))) =
        A + (if a = b then A+B else 0) := by
    rw [t _ (qP_mem_grading a b) _ (qP_mem_grading a b),plusForm_qP_qP,qw]
    by_cases h : a = b
    · subst b; simp [add_smul,add_assoc]
    simp [h]
  have qq : meanMap (inversionEmbedding.f (quadraticSum n)) = (300 : ℂ) • A + (12 : ℂ) • B := by
    simp only [quadraticSum,map_smul,map_sum,pair,Finset.sum_add_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,leech_rank,← Nat.cast_smul_eq_nsmul ℂ]
    module
  have ss : meanMap (inversionEmbedding.f (shellSum S n)) = A := by
    simp only [shellSum,map_smul,map_sum,fun i => sh (S.v i) (S.norm i),
      Finset.sum_const,Finset.card_univ,S.card,← Nat.cast_smul_eq_nsmul ℂ]
    module
  simp only [difference,map_sub,map_smul,qq,ss,t _ leechVOAPlus.conformal_mem _ leechVOAPlus.conformal_mem,ww]
  module

#print axioms leech_lines_exist
#print axioms difference_zero
end MonsterRoute.Canonical.ZhuTest
