import SquareHeads

/-! Taking the leading square component respects products with their
weight shift. Leading components of ordinary homogeneous inputs span
the same filtered piece as those inputs. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem head_product {p q : ℤ} {u v} (hu : u ∈ gradeLE V p) (hv : v ∈ gradeLE V q) (m : ℤ) :
    headAt V (p+q-m-1) (sqMode V m u v) =
      sqMode V m (headAt V p u) (headAt V q v) := by
  let B : A →ₗ[ℂ] A →ₗ[ℂ] A := LinearMap.mk₂ ℂ
    (fun x y => headAt V (p+q-m-1) (sqMode V m x y) -
      sqMode V m (headAt V p x) (headAt V q y))
    (by intros; simp only [map_add,LinearMap.add_apply]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_sub])
    (by intros; simp only [map_add]; abel)
    (by intros; simp only [map_smul,smul_sub])
  suffices B u v = 0 from sub_eq_zero.mp this
  refine square_span V (B.flip v).ker p ?_ hu
  intro i _ ip x hx _
  refine square_span V (B x).ker q ?_ hv
  intro j _ jq y hy _
  change headAt V (p+q-m-1) (sqMode V m x y) -
      sqMode V m (headAt V p x) (headAt V q y) = 0
  rw [head_on V (sqMode_mem_sqWeightSpace V hx hy m),head_on V hx,head_on V hy]
  by_cases a : i = p
  · by_cases b : j = q
    · simp [a,b]
    · simp [a,b]
  · simp [a,show i+j-m-1 ≠ p+q-m-1 by omega]

theorem round_span (S : Submodule ℂ A) (d : ℤ)
    (step : ∀ i : ℤ, 0 ≤ i → i ≤ d → V.grading i ≤ S) : gradeLE V d ≤ S := by
  apply iSup_le
  intro j
  by_cases h : 0 ≤ j.val
  · exact step j.val h j.property
  · rw [V.positivity _ (by omega)]
    exact bot_le

theorem heads_span (S : Submodule ℂ A) (d : ℤ)
    (step : ∀ i : ℤ, 0 ≤ i → i ≤ d → ∀ u ∈ V.grading i, headAt V i u ∈ S) :
    gradeLE V d ≤ S := by
  suffices ∀ n : ℕ, (n:ℤ)-1 ≤ d → gradeLE V ((n:ℤ)-1) ≤ S by
    by_cases neg : d < 0
    · rw [gradeLE_eq_bot V neg]; exact bot_le
    simpa [Int.toNat_of_nonneg (show 0 ≤ d+1 by omega)] using this (d+1).toNat (by omega)
  intro n
  induction n with
  | zero => intro; rw [gradeLE_eq_bot V (by norm_num)]; exact bot_le
  | succ n ih =>
    intro le
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega,gradeLE_split]
    have lower := ih (by omega)
    refine sup_le (fun u hu => ?_) lower
    simpa using S.add_mem (lower (head_diff V (by omega) hu)) (step n (by omega) (by omega) u hu)

#print axioms head_product
#print axioms heads_span
end MonsterRoute.Heat
