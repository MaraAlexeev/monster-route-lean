import TraceFrame
import ExplicitRoute
import VOA.Modularity.ZhuAlgebraFinite

/-! From line tests in just three lengths to a single scalar test for
the two Moonshine membership conditions. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen Triplet VOA.Moonshine AutMonster SigmaTop ConwayNorton.M8 GriessDictionary
open VOA.Classification.COne PlusUnitary

set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem scalar_from_plus
    (h : ∀ j : Inclusion leechVOAPlus VnatVOA, ∀ x ∈ leechVOAPlus.grading 2,
      mk VnatVOA (j.f x) = 0) : scalar VnatVOA = ⊤ := by
  apply triality_cover
  intro j x
  have cover : (scalar VnatVOA).comap j.f = ⊤ := by
    apply lattice_cover
    intro i y
    let k := j.comp i
    let S := (scalar VnatVOA).comap k.f
    have top : S = ⊤ := by
      apply zhuGenerated_weightTwo
      · change k.f V0P.vacuum ∈ scalar VnatVOA
        rw [k.hom.map_vacuum]
        exact (scalar_iff _).mpr ⟨1,one_smul _ _⟩
      · exact fun _ m => scalar_of_O (map_O k m)
      · intro a ha b hb
        change k.f _ ∈ scalar VnatVOA
        rw [zhu_map]
        exact scalar_mul ha hb
      · exact fun a ha => scalar_of_O ((mk_eq_zero_iff _).mp (h j _ (i.grade 2 ha)))
    exact show y ∈ S by rw [top]; trivial
  exact show x ∈ (scalar VnatVOA).comap j.f by rw [cover]; trivial

local notation "Z" => VOA.A VnatVOA
local instance : Ring Z := instRingA VnatVOA
local instance : Algebra ℂ Z := instAlgebraA VnatVOA
local instance : FiniteDimensional ℂ Z := finiteDimensional_A_of_C2Cofinite VnatVOA moon_cofinite

def regular : Vnat →ₗ[ℂ] Module.End ℂ Z :=
  (Algebra.lmul ℂ Z).toLinearMap.comp (mk VnatVOA)

def energyTrace : ℝ :=
  (LinearMap.trace ℂ Z (regular VnatVOA.conformalVector)).re

def LineTest : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m), m = 2 ∨ m = 4 ∨ m = 8 →
    let V := V2mPlus m hm
    letI := instRingA V
    letI := instAlgebraA V
    ∀ f : VOA.A V →ₐ[ℂ] Module.End ℂ Z,
      0 ≤ (LinearMap.trace ℂ Z (f (mk V V.conformalVector))).re ∧
      ((LinearMap.trace ℂ Z (f (mk V V.conformalVector))).re = 0 →
        f (mk V V.conformalVector) = 0 ∧ f (mk V (EP m hm)) = 0)

variable (j : Inclusion leechVOAPlus VnatVOA)

def actPlus := regular.comp j.f
def trPlus := (LinearMap.trace ℂ Z).comp (actPlus j)

private theorem test_quad (test : LineTest) (m : ℕ) (hm : 1 ≤ m)
    (small : m = 2 ∨ m = 4 ∨ m = 8) (a : leech.carrier)
    (ha : leech.form a a = 2 * (m : ℤ)) :
    0 ≤ (trPlus j (quad a a)).re ∧
    ((trPlus j (quad a a)).re = 0 →
      actPlus j (quad a a) = 0 ∧ actPlus j (frameX0P a) = 0) := by
  let k := gradedLine m hm a ha
  let g : GradedMap (V2mPlus m hm) VnatVOA :=
    ⟨j.f.comp k.f,
      ⟨(congrArg j.f k.hom.map_vacuum).trans j.hom.map_vacuum,fun x n y =>
        (congrArg j.f (k.hom.map_smul x n y)).trans (j.hom.map_smul _ _ _)⟩,
      fun x => (congrArg j.f (k.energy x)).trans (j.hom.map_L j.conformal 0 _)⟩
  let := instRingA (V2mPlus m hm)
  let := instAlgebraA (V2mPlus m hm)
  have t := test m hm small ((Algebra.lmul ℂ Z).comp g.algebraMap)
  let w := plusLine m hm a (V2mPlus m hm).conformalVector
  change 0 ≤ (trPlus j w).re ∧ ((trPlus j w).re = 0 →
    actPlus j w = 0 ∧ actPlus j (plusLine m hm a (EP m hm)) = 0) at t
  have p : 0 < 4 * (m : ℝ) := by positivity
  have q : quad a a = (4*(m : ℂ)) • w := plusLine_omega m hm a ha
  have e : (trPlus j (quad a a)).re = 4 * (m : ℝ) * (trPlus j w).re := by
    rw [q,map_smul,smul_eq_mul]
    simp [Complex.mul_re]
  rw [e]
  refine ⟨mul_nonneg p.le t.1,fun z => ?_⟩
  obtain ⟨h,b⟩ := t.2 ((mul_eq_zero.mp z).resolve_left p.ne')
  rw [plusLine_exp,map_smul] at b
  exact ⟨by rw [q,map_smul,h,smul_zero],(smul_eq_zero.mp b).resolve_left (latCob_ne_zero _ _ _ _)⟩

private theorem kill_plus (test : LineTest) (zero : energyTrace = 0) :
    ∀ x ∈ leechVOAPlus.grading 2, mk VnatVOA (j.f x) = 0 := by
  have z : (trPlus j leechVOAPlus.conformalVector).re = 0 := by
    change (LinearMap.trace ℂ Z (regular (j.f _))).re = 0
    rw [j.conformal]
    exact zero
  have q := trace_frame (actPlus j) (trPlus j) (by
    intro a ha
    rcases ha with h|h
    · have t := test_quad j test 4 (by decide) (by decide) a h
      exact ⟨t.1,fun e => (t.2 e).1⟩
    · have t := test_quad j test 8 (by decide) (by decide) a h
      exact ⟨t.1,fun e => (t.2 e).1⟩) z
  have sub : leechVOAPlus.grading 2 ≤ LinearMap.ker (actPlus j) := by
    rw [leechVOAPlus_grading_two_eq_span,Submodule.span_le]
    rintro _ (⟨⟨a,b⟩,rfl⟩|⟨a,ha,rfl⟩)
    · exact LinearMap.mem_ker.mpr (by change actPlus j (qP a b) = 0; rw [qP_eq_frameQuad]; apply q)
    · have e : actPlus j (quad a a) = 0 := by rw [quad,dV_eq_frameQuad]; apply q
      exact LinearMap.mem_ker.mpr (((test_quad j test 2 (by decide) (by decide) a ha).2
        (by simp [trPlus,e])).2)
  intro x hx
  apply Algebra.lmul_injective (R := ℂ)
  rw [map_zero]
  exact sub hx

theorem trace_criterion (test : LineTest) : energyTrace = 0 ↔ Two := by
  constructor
  · intro zero
    have all := scalar_from_plus (fun j => kill_plus j test zero)
    intro x hx
    obtain ⟨c,hc⟩ := (scalar_iff x).mp (by rw [all]; trivial)
    have m : c • VnatVOA.vacuum - x ∈ O VnatVOA :=
      (mk_eq_zero_iff _).mp (by rw [map_sub,map_smul,hc,sub_self])
    have hv : VnatVOA.vacuum ∈ Omega (adjointWeakModule VnatVOA) := by
      intro k u hu i le
      rcases lt_or_ge k 0 with neg|nn
      · rw [VnatVOA.positivity _ neg,Submodule.mem_bot] at hu
        simp [hu]
      exact (VnatVOA.creation u).2 i (by omega)
    have t := O_annihilates_Omega (adjointWeakModule VnatVOA) m hv
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      oLevW_homogeneous _ _ VnatVOA.vacuum_mem,oLevW_homogeneous _ _ hx] at t
    change c • VnatVOA.smul _ (-1) VnatVOA.vacuum - VnatVOA.smul x 1 VnatVOA.vacuum = 0 at t
    rw [PreVertexAlgebra.smul_def,PreVertexAlgebra.smul_def,(VnatVOA.creation _).1,(VnatVOA.creation x).2 1 (by decide),sub_zero] at t
    have z := (smul_eq_zero.mp t).resolve_right VnatVOA_vacuum_ne_zero
    exact (mk_eq_zero_iff _).mp (by rw [← hc,z,zero_smul])
  · intro two
    have e := (mk_eq_zero_iff _).mpr (two VnatVOA.conformal_mem)
    simp [energyTrace,regular,e]

#print axioms trace_criterion
end MonsterRoute.Canonical.ZhuTest
