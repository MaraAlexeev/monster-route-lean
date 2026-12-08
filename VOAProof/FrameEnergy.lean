import TraceCriterion
import RationalEnergy

/-! Energy splits into 24 line energies. For rationality of traces
only the norm-eight axes are needed. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.Moonshine AutMonster GriessDictionary VOA.Classification.COne

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def axisMap (i : Fin 24) : GradedMap (V2mPlus 4 (by decide)) VnatVOA :=
  let j := inversionEmbedding
  let k := gradedLine 4 (by decide) (conwayAxis i) (by
    rw [form_conwayAxis_conwayAxis,ite_eq_left rfl]; decide)
  ⟨j.f.comp k.f,
    ⟨(congrArg j.f k.hom.map_vacuum).trans j.hom.map_vacuum,fun x n y =>
      (congrArg j.f (k.hom.map_smul x n y)).trans (j.hom.map_smul _ _ _)⟩,
    fun x => (congrArg j.f (k.energy x)).trans (j.hom.map_L j.conformal 0 _)⟩

theorem axis_sum : ∑ i, (axisMap i).f (V2mPlus 4 (by decide)).conformalVector =
    VnatVOA.conformalVector := by
  have a (i) : quad (conwayAxis i) (conwayAxis i) = (16 : ℂ) •
      plusLine 4 (by decide) (conwayAxis i) (V2mPlus 4 (by decide)).conformalVector := by
    have t := plusLine_omega 4 (by decide) (conwayAxis i)
      (by rw [form_conwayAxis_conwayAxis,ite_eq_left rfl]; decide)
    norm_num at t
    exact t
  have e := congrArg inversionEmbedding.f total_quad
  simp only [a,← Finset.smul_sum,map_smul,map_sum] at e
  exact smul_right_injective _ (by norm_num : (16 : ℂ) ≠ 0) e

theorem rational_of_axes (h : RationalEnergy (V2mPlus 4 (by decide))) :
    RationalEnergy VnatVOA := by
  let := instRingA (V2mPlus 4 (by decide))
  let := instAlgebraA (V2mPlus 4 (by decide))
  let := instRingA VnatVOA
  let := instAlgebraA VnatVOA
  intro M _ _ _ f
  choose q hq using fun i => h M (f.comp (axisMap i).algebraMap)
  refine ⟨∑ i, q i,?_⟩
  rw [← axis_sum,map_sum,map_sum,map_sum,Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hq i

theorem trace_of_sixth (rat : RationalEnergy (V2mPlus 4 (by decide)))
    (six : sixthVector VnatVOA ∈ poleSpace VnatVOA) : energyTrace = 0 := by
  let : FiniteDimensional ℂ (VOA.A VnatVOA) :=
    finiteDimensional_A_of_C2Cofinite VnatVOA moon_cofinite
  exact (congrArg Complex.re (energy_zero VnatVOA (rational_of_axes rat) six)).trans Complex.zero_re

#print axioms axis_sum
#print axioms rational_of_axes
#print axioms trace_of_sixth
end MonsterRoute.Canonical.ZhuTest
