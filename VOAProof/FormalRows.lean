import SeriesReading
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! If a formal functional is nonzero on a finite window, analytic
relations annihilating it cannot span that window at any point of
absolute convergence. The functional itself may be divergent. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open Module PowerSeries
variable {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (L : E →ₗ[ℂ] Series) (q : ℂ)

def rows : Submodule ℂ E where
  carrier := {x | ∃ f : ι → Series, (∀ i, reads q (f i) (b.repr x i)) ∧
    ∑ i, f i * L (b i) = 0}
  zero_mem' := ⟨fun _ => 0,fun _ => by simpa using reads.zero q,by simp⟩
  add_mem' := by
    rintro x y ⟨f,a,c⟩ ⟨g,d,e⟩
    exact ⟨fun i => f i + g i,fun i => by simpa using (a i).add (d i),
      by simp only [add_mul,Finset.sum_add_distrib,c,e,add_zero]⟩
  smul_mem' := by
    rintro z x ⟨f,a,c⟩
    exact ⟨fun i => C z * f i,fun i => by simpa using (reads.const q z).mul (a i),
      by simp only [mul_assoc,← Finset.mul_sum,c,mul_zero]⟩

omit [DecidableEq ι] in
theorem row_of_sum {κ : Type*} (s : Finset κ) (x : κ → E) (f : κ → Series) (a : κ → ℂ)
    (value : ∀ j ∈ s, reads q (f j) (a j)) (zero : ∑ j ∈ s, f j * L (x j) = 0) :
    ∑ j ∈ s, a j • x j ∈ rows b L q := by
  refine ⟨fun i => ∑ j ∈ s, f j * C (b.repr (x j) i),fun i => ?_,?_⟩
  · simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    exact reads.sum _ fun j hj => (value j hj).mul (reads.const _ _)
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) zero
  intro j _
  rw [← Finset.mul_sum]
  have t := congrArg L (b.sum_repr (x j))
  rw [map_sum] at t
  simp only [map_smul,PowerSeries.smul_eq_C_mul] at t
  rw [t]

theorem dependent (ne : L ≠ 0) (v : ι → E) (all : ∀ j, v j ∈ rows b L q) :
    b.det v = 0 := by
  have h (j) : ∃ f : ι → Series, (∀ i, reads q (f i) (b.repr (v j) i)) ∧
      ∑ i, f i * L (b i) = 0 := all j
  choose f ev zero using h
  let M : Matrix ι ι Series := Matrix.of f
  have t : reads q M.det (b.toMatrix v).transpose.det := reads.det ev
  rw [Matrix.det_transpose] at t
  by_contra nz
  have mn := t.ne nz
  have van : M.mulVec (fun i => L (b i)) = 0 := funext zero
  have e := Matrix.eq_zero_of_mulVec_eq_zero mn van
  exact ne (b.ext fun i => congrFun e i)

#print axioms dependent
end MonsterRoute.Heat
