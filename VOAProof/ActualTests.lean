import PointTests
import DistinctTests
import FourierProbes
import PrimeCurrent

/-! All the test columns are ordinary one-point functions on the
given lowest-weight modules. No spanning or trace law is assumed. -/
noncomputable section
namespace MonsterRoute.Three
open VOA MonsterRoute.Torsion Complex
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {p : ℕ} [Fact p.Prime] {L : Plane p → LWModule U}

def actual (simple : ∀ x, (L x).isMod.IsIrreducible) (v : Test U) (z : ℂ) : Chart p :=
  fun a j => columnAt (family simple) (fun x => (L x).h) z v (a,j)

def vacuumTest (U : VertexOperatorAlgebra A) : Test U :=
  ⟨0,U.vacuum,vacuum_mem_sqWeightSpace_zero U⟩

theorem actual_vacuum (simple : ∀ x, (L x).isMod.IsIrreducible) (z : UpperHalfPlane) :
    actual simple (vacuumTest U) z = values L z := by
  funext a j
  rw [actual,columnAt,traceBlock_coe,traceFun]
  simp only [vacuumTest,torusOnePoint_vacuum]
  rfl

theorem actual_T (simple : ∀ x, (L x).isMod.IsIrreducible)
    (charge : U.centralCharge = 24) (s : Spectrum L) (v : Test U) (z : ℂ) (hz : z ∈ upper) :
    actual simple v (z+1) = splitT (actual simple v z) := by
  funext a j
  let w : UpperHalfPlane := ⟨z,hz⟩
  have e : ((ModularGroup.T • w : UpperHalfPlane) : ℂ) = z+1 := by
    rw [UpperHalfPlane.modular_T_smul]
    simp [UpperHalfPlane.coe_vadd,w,add_comm]
  have phase : tEigen U (fun x => (L x).h) (a,j) = ZMod.stdAddChar (a*j) := by
    obtain ⟨n,eq⟩ := s.residue a j _ (L (a,j)).realized
    rw [tEigen,modularTEntry,eq,charge,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
      exp_eq_exp_iff_exists_int]
    refine ⟨n-1,?_⟩
    push_cast
    ring
  change traceBlock (family simple) (fun x => (L x).h) (a,j) v.v (z+1) =
    ZMod.stdAddChar (a*j) * traceBlock (family simple) (fun x => (L x).h) (a,j) v.v w
  rw [← e,traceBlock_coe,traceBlock_coe,traceFun_T_smul _ _ (lowest simple) v.mem,phase]

theorem actual_tests (sr : StronglyRational U) (charge : U.centralCharge = 24)
    (s : Spectrum L) (simple : ∀ x, (L x).isMod.IsIrreducible)
    (faithful : ∀ i j, LWModule.Iso U (L i) (L j) → i = j) :
    TestData Test.k (actual simple) := by
  constructor
  · intro v x
    unfold col fourier traceRow
    apply DifferentiableOn.fun_sum
    intro j _
    apply DifferentiableOn.const_mul
    have gr := fun i => onePointSubexp_of_c2 U _ (lowest simple i)
      (vacuumGradeZero_holds U) sr.c2Cofinite
    exact (traceBlock_isAnalyticBlock _ _ (lowest simple) gr (x.1,j)).holo v.v
  · intro v x z hz
    rw [col,actual_T simple charge s v z hz]
    exact row_T _ _ _
  · refine ⟨upper,open_upper,⟨Complex.I,by simp [upper]⟩,Set.Subset.rfl,?_⟩
    intro z hz x
    exact probes_of_span _ (point_spans _ _ sr.c2Cofinite (lowest simple)
      (distinguish sr simple faithful) z hz) _ x

#print axioms actual_vacuum
#print axioms actual_T
#print axioms actual_tests
end MonsterRoute.Three
