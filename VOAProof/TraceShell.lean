import TraceAverage

/-! The same shell identities used for holomorphicity can also
evaluate a quadratic reading on weight-six poles by taking a trace. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster MonsterAction MonsterGriess GriessDictionary
open Canonical Canonical.ZhuTest Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
local notation "V" => VnatVOA
local notation "B" => MoonTwo
local notation "w" => VnatVOA.conformalVector
local notation "Q" => SimpleNat.natForm

open VOA.LatGen VOA.IntegralLattice SigmaTop Kissing
local notation "o" => vnatConformalTwo
local notation "tr" => LinearMap.trace ℂ MoonTwo
local notation "j" => inversionEmbedding
local notation "W" => leechVOAPlus
variable (D : End ℂ MoonTwo) (F : Vnat →ₗ[ℂ] ℂ)
    (kill : D o = 0) (pair : ∀ x : MoonTwo, form (D x) x = F (pole VnatVOA x.val x.val))

include kill pair
section
variable [Fintype (Aut VnatVOA)]

theorem read_mean (x : MoonTwo) (orth : form x o = 0) :
    F (meanMap (pole VnatVOA x.val x.val)) = tr D * form x x := by
  rw [← scalar_trace D kill x orth,averaged_form]
  change F (average VnatVOA _) = _
  rw [average,map_smul,smul_eq_mul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [pair]
  change F (g (pole VnatVOA x.val x.val)) = F (pole VnatVOA (g x.val) (g x.val))
  simp only [pole,map_add,map_smul,g.map_smul']

theorem read_short {x : leech.carrier} (hx : leech.form x x = 4) :
    F (meanMap (inversionEmbedding.f (shortProduct 6 x +
      (2:ℂ) • shortProduct 5 x + shortProduct 4 x))) = tr D := by
  let f : Inclusion W V := j
  let a := frameX0P x
  let u : MoonTwo := ⟨f.f a,f.grade 2 (frameX0P_mem_grading_two hx)⟩
  have incl (b d) : Q (f.f b) (f.f d) = plusForm b d := natForm_untwisted b d
  have orth : form u o = 0 := by
    change Q (f.f a) w = 0
    rw [← f.conformal]
    rw [incl]
    have nz : x ≠ 0 := by intro z; simp [z] at hx
    rw [← natForm_untwisted,SimpleNat.natForm_symm,natForm_untwisted,w_sum]
    simp only [a,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
      plusForm_qP_frameX0P _ _ nz,Finset.sum_const_zero,smul_zero]
  have norm : form u u = 2 * latticeCocycle leech x x := by
    change Q (f.f a) (f.f a) = _
    rw [incl]
    rw [show a = frameX0P x from rfl,plusForm_frameX0P_frameX0P hx,ite_eq_left (Or.inl rfl)]
  have nz : 2 * latticeCocycle leech x x ≠ 0 := mul_ne_zero (by norm_num)
    (left_ne_zero_of_mul (by rw [latticeCocycle_sq]; exact one_ne_zero))
  let c := (2 * latticeCocycle leech x x)⁻¹
  have eq : inversionEmbedding.f (shortProduct 6 x + (2:ℂ) • shortProduct 5 x + shortProduct 4 x) =
      c • pole VnatVOA u.val u.val := by
    change f.f (c • (W).smul a (-3) a + (2:ℂ) • c • (W).smul a (-2) a +
      c • (W).smul a (-1) a) = c • pole VnatVOA (f.f a) (f.f a)
    simp only [map_add,map_smul,f.hom.map_smul,pole,smul_add]
    rw [smul_comm (2:ℂ)]
  rw [eq,map_smul,map_smul,read_mean D F kill pair u orth,norm,smul_eq_mul]
  unfold c
  rw [mul_comm (tr D),← mul_assoc,inv_mul_cancel₀ nz,one_mul]

end

theorem trace_six : F (sixthVector VnatVOA) = tr D := by
  classical
  let _ := ConwayNorton.M8.finite_autVnat
  let _ := Fintype.ofFinite (Aut VnatVOA)
  obtain ⟨S⟩ := leech_lines_exist
  have h := shell_equations S
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => read_short D F kill pair (S.norm i))
  rw [sixth_eq,← mean_shell h 6 (by decide) (by decide),
    ← mean_shell h 5 (by decide) (by decide),← mean_shell h 4 (by decide) (by decide)]
  simp only [shellSum,map_smul,map_sum,map_add,Finset.sum_add_distrib,← Finset.mul_sum,
    smul_eq_mul,Finset.sum_const,Finset.card_univ,S.card,← Nat.cast_smul_eq_nsmul ℂ] at t ⊢
  push_cast at t
  linear_combination t/98280

#print axioms trace_six
end MonsterRoute.Involutions
