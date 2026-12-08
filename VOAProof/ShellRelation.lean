import ShellAverage

/-! Three explicit equalities inside the inversion-fixed Leech theory
suffice for the trace identity. All averaging takes place after the
conformal inclusion. -/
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
local notation "T" => leechVOAPlus.L (-1)
local notation "U" => leechVOAPlus.L (-2)

def remainder (S : System leech) : ℕ → VPlus
  | 4 => (1/21229 : ℂ) • difference S 4
  | 5 => (1/21229 : ℂ) • difference S 5
  | 6 => (-11/36049 : ℂ) • difference S 6 +
      (2304/58868017 : ℂ) • U (difference S 4) +
      (192/4528309 : ℂ) • T (T (difference S 4))
  | _ => 0

def ShellEquations (S : System leech) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 6 → shellSum S n =
    (196883 : ℂ)⁻¹ • descendant W n + remainder S n

section
variable [Fintype (Aut V)]

private theorem mean_L (i : ℤ) (x : VPlus) :
    meanMap (inversionEmbedding.f (leechVOAPlus.L i x)) = VnatVOA.L i (meanMap (inversionEmbedding.f x)) := by
  let f : Inclusion W V := j
  exact (congrArg meanMap (f.hom.map_L f.conformal i x)).trans (average_L V i _).symm

private theorem mean_desc (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    meanMap (inversionEmbedding.f ((196883 : ℂ)⁻¹ • descendant W n)) = descendant V n := by
  let f : Inclusion W V := j
  have m : f.f (descendant W n) = descendant V n := by
    interval_cases n <;> simp only [descendant,map_add,map_smul,
      f.hom.map_L f.conformal,f.conformal]
  change meanMap (f.f _) = _
  rw [map_smul,m,map_smul]
  have eq (g : Aut V) : (asInclusion g).f (descendant V n) = descendant V n :=
    (fixed_descendant V n hi).2 g
  have nz : (Fintype.card (Aut V) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (196883 : ℂ)⁻¹ • average V (descendant V n) = _
  simp only [average,eq,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,div_mul_cancel₀ _ nz,inv_mul_cancel₀ (by norm_num : (196883 : ℂ) ≠ 0),one_smul]

theorem mean_shell {S : System leech} (h : ShellEquations S)
    (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    meanMap (inversionEmbedding.f (shellSum S n)) = descendant V n := by
  rw [h n lo hi,map_add,map_add,mean_desc n lo hi]
  suffices meanMap (inversionEmbedding.f (remainder S n)) = 0 by rw [this,add_zero]
  interval_cases n <;> simp only [remainder,map_add,map_smul,mean_L,difference_zero,
    map_zero,smul_zero,add_zero]

private theorem mean_short_pole (x : leech.carrier) (hx : leech.form x x = 4) :
    meanMap (inversionEmbedding.f (shortProduct 6 x + (2 : ℂ) • shortProduct 5 x + shortProduct 4 x))
      ∈ poleSpace V := by
  let f : Inclusion W V := j
  let a := frameX0P x
  have ha := f.grade 2 (frameX0P_mem_grading_two hx)
  let c := (2 * latticeCocycle leech x x)⁻¹
  have eq : shortProduct 6 x + (2 : ℂ) • shortProduct 5 x + shortProduct 4 x =
      c • pole W a a := by
    change c • leechVOAPlus.smul a (-3) a + (2 : ℂ) • c • leechVOAPlus.smul a (-2) a +
        c • leechVOAPlus.smul a (-1) a = _
    rw [smul_comm (2 : ℂ),pole,smul_add,smul_add]
  rw [eq,map_smul,map_smul]
  apply Submodule.smul_mem
  change average V (f.f (pole W a a)) ∈ _
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun g _ => Submodule.subset_span ?_
  let k := asInclusion g
  refine ⟨k.f (f.f a),k.grade 2 ha,k.f (f.f a),k.grade 2 ha,?_⟩
  change k.f (f.f (pole W a a)) = _
  simp only [pole,map_add,map_smul,f.hom.map_smul,k.hom.map_smul]

end

theorem shell_relation {S : System leech} (h : ShellEquations S) :
    sixthVector V ∈ poleSpace V := by
  classical
  let := ConwayNorton.M8.finite_autVnat
  let := Fintype.ofFinite (Aut V)
  have t : (∑ i, meanMap (inversionEmbedding.f (shortProduct 6 (S.v i) +
      (2 : ℂ) • shortProduct 5 (S.v i) + shortProduct 4 (S.v i)))) ∈ poleSpace V :=
    Submodule.sum_mem _ fun i _ => mean_short_pole (S.v i) (S.norm i)
  have z := (poleSpace V).smul_mem (98280 : ℂ)⁻¹ t
  rw [sixth_eq,← mean_shell h 6 (by decide) (by decide),
    ← mean_shell h 5 (by decide) (by decide),← mean_shell h 4 (by decide) (by decide)]
  simp only [shellSum,map_smul,map_sum,map_add,Finset.sum_add_distrib,
    ← Finset.smul_sum,smul_add] at z ⊢
  rw [smul_comm (2 : ℂ)]
  exact z

theorem trace_from_shell {S : System leech} (h : ShellEquations S) : energyTrace = 0 :=
  trace_from_relation (shell_relation h)

#print axioms shell_relation
#print axioms trace_from_shell
end MonsterRoute.Canonical.ZhuTest
