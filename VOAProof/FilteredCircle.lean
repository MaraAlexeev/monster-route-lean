import HeadProduct
import ModeTrace
import VOA.Modularity.CuspDegeneration

/-! The shifted circle product and the square minus-two mode have
the same leading square component. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

variable {p q : ℤ} {u v : A} (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
include hu hv

theorem cut_at {K : ℕ} (le : p+q ≤ K) (i : ℤ) (hi : K ≤ i) : V.smul u i v = 0 := by
  have h := V.smul_mem_grading hu hv i
  rwa [V.positivity _ (by omega),Submodule.mem_bot] at h

theorem sq_filtered (m : ℤ) (hm : -2 ≤ m) :
    sqMode V m u v ∈ gradeLE V (p+q-m-1) := by
  rw [sqMode_of_mem_grading V hu,vSqZ_eq_sum_Ico V hm _ _ (cut_at V hu hv
    (K := (p+q).toNat) (by omega))]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases lt : i < m
  · rw [sqBracketCoeffZ_of_lt _ lt,zero_smul]; exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (mem_gradeLE_of_mem_grading V (by omega) (V.smul_mem_grading hu hv i))

theorem sq_first :
    headAt V (p+q+1) (sqMode V (-2) u v) = headAt V (p+q+1) (V.smul u (-2) v) := by
  rw [sqMode_of_mem_grading V hu,vSqZ_eq_sum_Ico V le_rfl _ _ (cut_at V hu hv
    (K := (p+q).toNat) (by omega)),map_sum,Finset.sum_eq_single (-2)]
  · rw [sqBracketCoeffZ_diag',one_smul]
  · intro i hi ne
    have := (mem_Ico.mp hi).1
    rw [map_smul,head_lower V (by omega) (mem_gradeLE_of_mem_grading V le_rfl
      (V.smul_mem_grading hu hv i)),smul_zero]
  · intro h; exact (h (mem_Ico.mpr ⟨le_rfl,by omega⟩)).elim

theorem circle_filtered (c : ℂ) (B : ℕ) :
    circle V u v (-2) c B ∈ gradeLE V (p+q+1) := by
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact mem_gradeLE_of_mem_grading V (by omega) (V.smul_mem_grading hu hv (-2+i))

theorem circle_first (c : ℂ) {B : ℕ} (pos : 0 < B) :
    headAt V (p+q+1) (circle V u v (-2) c B) = headAt V (p+q+1) (sqMode V (-2) u v) := by
  rw [sq_first V hu hv,circle,map_sum,Finset.sum_eq_single 0]
  · simp [cbinom]
  · intro i _ ne
    rw [map_smul,head_lower V (by omega) (mem_gradeLE_of_mem_grading V le_rfl
      (V.smul_mem_grading hu hv (-2+i))),smul_zero]
  · exact fun h => (h (mem_range.mpr pos)).elim

#print axioms circle_first
end MonsterRoute.Heat
