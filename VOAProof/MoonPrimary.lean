import TraceCriterion
import VOA.Moonshine.AutFaithfulAssembly
import VOA.Moonshine.FrameCount

/-! One primary state and a partner with vacuum leading coefficient
suffice for averaging. Take a shortest charge in the odd frame sector. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine AutMonster VOA.LatGen VOA.IntegralLattice
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def PrimaryPair {B : Type} [AddCommGroup B] [Module ℂ B]
    (V : VertexOperatorAlgebra B) (u v : B) : Prop :=
  u ∈ V.grading 2 ∧ v ∈ V.grading 2 ∧ V.L 1 u = 0 ∧ V.L 1 v = 0 ∧
  V.L 2 u = 0 ∧ V.L 2 v = 0 ∧ V.smul u 3 v = V.vacuum

private theorem odd_primary {a : leech.carrier} (ha : leech.form a a = 4)
    (odd : frameChar a = 1) : leechVOAPlus.L 2 (frameX0P a) = 0 := by
  have m := leechVOAPlus.smul_mem_grading leechVOAPlus.conformal_mem
    (frameX0P_mem_grading_two ha) 3
  norm_num at m
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (leechVOAPlus.vacuum_grade.le m)
  change c • leechVOAPlus.vacuum = leechVOAPlus.L 2 (frameX0P a) at hc
  have t := (mem_frameSector'.mp (frameX0_mem_frameSector_one (β := a) (by
    rw [mem_lambda0,odd]; decide)))
  rw [Extraspecial.sgn_one,neg_one_smul] at t
  let g := asInclusion plusFrameAut
  have neg : g.f (frameX0P a) = -frameX0P a := t
  have e := congrArg g.f hc
  rw [map_smul,g.hom.map_vacuum,hc,g.hom.map_L g.conformal,neg,map_neg] at e
  have z : (2 : ℂ) • leechVOAPlus.L 2 (frameX0P a) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

theorem moon_primary : ∃ u v, PrimaryPair VnatVOA u v := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < oddFour.card by
    rw [card_normFour_frameChar_one]; decide)
  rw [oddFour,Finset.mem_filter,mem_normFour] at ha
  let j : Inclusion leechVOAPlus VnatVOA := inversionEmbedding
  let u := j.f (frameX0P a)
  have grade : u ∈ VnatVOA.grading 2 := j.grade 2 (frameX0P_mem_grading_two ha.1)
  have one : VnatVOA.L 1 u = 0 := by
    unfold u
    rw [← j.hom.map_L j.conformal,InvForm.L_one_frameX0P,map_zero]
  have two : VnatVOA.L 2 u = 0 := by
    unfold u
    rw [← j.hom.map_L j.conformal,odd_primary ha.1 ha.2,map_zero]
  have neg : frameX0P (-a) = frameX0P a := by
    apply Subtype.ext
    change frameX0 (-a) = frameX0 a
    rw [frameX0,frameX0,neg_neg,add_comm]
  have s := frameX0P_smul_frameX0P_of_neg a (-a) (by rw [map_neg,ha.1]; decide)
  rw [map_neg,ha.1,neg,add_neg_cancel,frameX0P_zero,smul_smul] at s
  norm_num at s
  let c := latticeCocycle leech a (-a) * 2
  have nz : c ≠ 0 := mul_ne_zero (latticeCocycle_ne_zero _ _ _) (by norm_num)
  have p : VnatVOA.smul u 3 u = c • VnatVOA.vacuum := by
    unfold u
    rw [← j.hom.map_smul,← j.hom.map_vacuum,← map_smul]
    exact congrArg j.f s
  refine ⟨u,c⁻¹ • u,grade,Submodule.smul_mem _ _ grade,one,by rw [map_smul,one,smul_zero],
    two,by rw [map_smul,two,smul_zero],?_⟩
  rw [PreVertexAlgebra.smul_smul_right,p,inv_smul_smul₀ nz]

#print axioms moon_primary
end MonsterRoute.Canonical.ZhuTest
