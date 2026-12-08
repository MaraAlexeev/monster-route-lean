import FilteredCircle
import ScaleHead

/-! Identify the limiting bilinear expression with the ordinary
circle product on a finite window. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

def product (K : ℕ) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  sqMode V (-2) + ∑ m ∈ range K, cusp m • sqMode V m

theorem product_apply (K : ℕ) (u v : A) :
    product V K u v = sqMode V (-2) u v + ∑ m ∈ range K, cusp m • sqMode V m u v := by
  simp only [product,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply]

def width (D : ℕ) := 2*D+2

theorem cusp_zero : cusp 0 = -(1/12:ℂ) := by
  norm_num [cusp,zhuG_zero,bernoulli_two]

theorem even_terms (f : ℕ → A) (D : ℕ) :
    ∑ m ∈ range (width D), cusp m • f m =
      cusp 0 • f 0 + ∑ i ∈ range D, cusp (2*i+2) • f (2*i+2) := by
  induction D with
  | zero => norm_num [width,Finset.sum_range_succ,show cusp 1 = 0 by simp [cusp]]
  | succ D ih =>
    have z : cusp (2*D+2+1) = 0 := ite_eq_right (by omega)
    rw [show width (D+1) = width D+1+1 by unfold width; omega,
      Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    simp only [width,z,zero_smul,add_zero]
    rw [add_assoc]

theorem product_eq {p : ℕ} (hp : 0 < p) {q : ℤ} {u v}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) (D : ℕ) (le : (p:ℤ)+q+1 ≤ D) :
    product V (width D) u v = Pres V p u v 0 := by
  have t := negTwoFamily_cusp V hp u v
  rw [finsum_eq_sum_of_support_subset _ (s := range D)] at t
  · rw [product_apply,even_terms,cusp_zero]
    simp only [sqMode_of_mem_grading V hu,Int.toNat_natCast,Nat.cast_zero]
    have eq (i : ℕ) : cusp (2*i+2) = ((2*(i+2)-1:ℕ):ℂ) * zhuG (i+2) 0 := by
      rw [cusp,ite_eq_left (by omega),show (2*i+2)/2+1=i+2 by omega,
        show 2*(i+2)-1=2*i+2+1 by omega]
      push_cast
      rfl
    simp_rw [eq,show ∀ i : ℕ, ((2*i+2:ℕ):ℤ) = 2*((i:ℤ)+2)-2 by intro i; omega]
    rw [neg_smul,add_left_comm, t]
    abel
  intro i hi
  by_contra bad
  have big := le_of_not_gt (mt mem_range.mpr bad)
  have h := sq_filtered V hu hv (2*((i:ℤ)+2)-2) (by omega)
  rw [gradeLE_eq_bot V (by omega),Submodule.mem_bot,sqMode_of_mem_grading V hu,
      Int.toNat_natCast] at h
  exact hi (by simp only [h,smul_zero])

#print axioms product_eq
end MonsterRoute.Heat
