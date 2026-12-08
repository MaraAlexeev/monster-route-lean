import VOA.Modularity.FibreIndependence
import VOA.Modularity.SlashAmbientObstruction
import VOA.Modularity.BlockGrowth
import VOA.Modularity.BlockFiniteDim
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! At every point of the upper half-plane, one-point tests of
integral square weights span the whole space of columns. This uses
determination of an analytic block by all its values at one point. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Finset
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

structure Test (U : VertexOperatorAlgebra A) where
  k : ℕ
  v : A
  mem : v ∈ sqWeightSpace U (k:ℂ)

variable {D : Type} [Fintype D] [DecidableEq D]
    (M : D → IrrModule U) (h : D → ℂ)

def columnAt (z : ℂ) (v : Test U) (x : D) := traceBlock M h x v.v z

theorem point_separates (fin : C2Cofinite U)
    (cw : ∀ i, HasConformalWeight (M i).isMod (h i))
    (ind : TraceIndependent M h) (z : ℂ) (hz : z ∈ imGT 0)
    (c : D → ℂ) (van : ∀ v : Test U, ∑ i, c i * columnAt M h z v i = 0) :
    c = 0 := by
  let F := ∑ i, c i • traceBlock M h i
  have gr := fun i => onePointSubexp_of_c2 U _ (cw i) (vacuumGradeZero_holds U) fin
  have b : IsAnalyticBlock U F := by
    apply (mem_analyticBlocks U F).mp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (traceBlock_isAnalyticBlock M h cw gr i)
  let l : A →ₗ[ℂ] ℂ :=
    { toFun := fun v => F v z
      map_add' := fun v w => b.addv v w z
      map_smul' := fun a v => b.smulv a v z }
  have all (v : A) : F v z = 0 := by
    apply eq_zero_of_forall_sqWeightSpace_nat_C U l _ v
    intro k u hu
    change F u z = 0
    simpa only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,columnAt] using van ⟨k,u,hu⟩
  apply ind c
  intro k v _ τ
  have e := b.eq_zero_of_eq_zero_at hz all v _ (coe_mem_imGT_zero τ)
  simpa only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,traceBlock_coe] using e

theorem point_spans (fin : C2Cofinite U)
    (cw : ∀ i, HasConformalWeight (M i).isMod (h i))
    (ind : TraceIndependent M h) (z : ℂ) (hz : z ∈ imGT 0) (w : D → ℂ) :
    w ∈ Submodule.span ℂ (Set.range (columnAt M h z)) := by
  by_contra outside
  obtain ⟨l,ne,ker⟩ := Submodule.exists_le_ker_of_notMem outside
  let e (i j : D) : ℂ := if i = j then 1 else 0
  have expand (x : D → ℂ) : ∑ i, l (e i) * x i = l x := by
    have eq : ∑ i, x i • e i = x := by
      funext j
      simp [Finset.sum_apply,e]
    conv_rhs => rw [← eq,map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  have zero : (fun i => l (e i)) = 0 := by
    apply point_separates M h fin cw ind z hz
    intro v
    rw [expand]
    exact ker (Submodule.subset_span ⟨v,rfl⟩)
  apply ne
  rw [← expand]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun zero i) _

#print axioms point_separates
#print axioms point_spans
end MonsterRoute.Three
