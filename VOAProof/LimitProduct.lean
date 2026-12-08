import CuspProduct
import WindowRows
import ShiftSides

/-! Each fractional relation supplies an ordinary limiting product
on the leading square components of the two inputs. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

variable {D : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℂ (gradeLE V D))
    (P : A →ₗ[ℂ] (gradeLE V D)) (L : A →ₗ[ℂ] Series) {N : ℕ}
local notation "E" => gradeLE V D


open Offset

theorem limit_product (inv : retracts V P) {p q : ℤ} {u v : A}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q) (le : p+q+1 ≤ D)
    (r : Fin N) (c : ℂ) (B : ℕ) (pos : 0 < B) (K : ℕ)
    (rel : L (circle V u v (-2) c B) + ∑ m ∈ range K,
      thermalSeries (left r) (right r) m * L (sqMode V m u v) = 0) :
    product V K (headAt V p u) (headAt V q v) ∈ reached V b P L N := by
  let d := p+q+1
  let y := circle V u v (-2) c B
  let z := fun m : ℕ => sqMode V m u v
  have hy : y ∈ gradeLE V d := circle_filtered V hu hv _ _
  have hz (m : ℕ) : z m ∈ gradeLE V (d-m-2) := by
    rw [show d-m-2 = p+q-m-1 by unfold d; omega]
    exact sq_filtered V hu hv _ (by omega)
  have inY : y ∈ E := gradeLE_mono V le hy
  have inZ (m) : z m ∈ E := gradeLE_mono V (by unfold d; omega) (hz m)
  let w := fun x => y + ∑ m ∈ range K, thermal (shift r) m x • z m
  have inside (x) : w x ∈ E := Submodule.add_mem _ inY
    (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (inZ m))
  refine reaches V b P L N inv (fun x => scale x ^ d • w x)
    (fun x => Submodule.smul_mem _ _ (inside x)) ?_ ?_
  · intro x hx
    rw [map_smul]
    apply Submodule.smul_mem
    simp only [w,map_add,map_sum,map_smul]
    refine sum_row V b L (f := thermalSeries (left r) (right r))
      (fun m => thermal_reads r.pos hx _ _ rfl rfl m) ?_
    simp only [LinearMap.comp_apply,returns V P inv inY,returns V P inv (inZ _)]
    exact rel
  intro f
  have a := leading V f hy
  have parts (m : ℕ) := weighted_leading V f (bounds r).1 (bounds r).2 d m (hz m)
  have t := a.add (tendsto_finsetSum (range K) (fun m _ => parts m))
  have hp := mem_gradeLE_of_mem_grading V le_rfl hu
  have hq := mem_gradeLE_of_mem_grading V le_rfl hv
  have ey : headAt V d y = sqMode V (-2) (headAt V p u) (headAt V q v) := by
    unfold d y
    rw [circle_first V hu hv _ pos,show p+q+1 = p+q-(-2)-1 by omega,head_product V hp hq]
  have ez (m : ℕ) : headAt V (d-m-2) (z m) = sqMode V m (headAt V p u) (headAt V q v) := by
    rw [show d-m-2 = p+q-m-1 by unfold d; omega]
    exact head_product V hp hq _
  simp only [ey,ez] at t
  simpa only [w,product_apply,map_smul,map_add,map_sum,smul_eq_mul,mul_add,Finset.mul_sum] using t

#print axioms limit_product
end MonsterRoute.Heat
