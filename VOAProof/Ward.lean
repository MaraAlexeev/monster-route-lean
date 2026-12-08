import CircleTrace
import SideSeries

/-! A formal trace identity for a fractional eigenspace. The same
scalar series work for every lowest twisted module. No convergence
of a character or a one-point function enters this calculation. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {N : ℕ} (s : Sample g N)
local notation "M" => s.carrier
local notation "T" => s.twist

open Offset
variable (per : g^N = 1) {p : ℕ} (hp : 0 < p) {q : ℤ} {u v : A}
    (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    {j : ℕ} (phase : u ∈ g.twistedEigenspace N j) (r : Fin N) (hr : ((r.val:ℤ)+j)%N = 0)
    (K : ℕ) (cut : ∀ i : ℤ, K ≤ i → V.smul u i v = 0)

include per hp hu hv phase hr cut


theorem negative_side (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (left r).d (weight (left r) (-1) m) * Z s (vSqZ V u p m v)) =
    ∑ i ∈ range k, -((i:ℂ)+1) * tr s k (pair s p q u v (-((left r).d i:ℤ))) := by
  refine recover (left r).large K _ _ (fun i z =>
    -((i:ℂ)+1) * tr s z (pair s p q u v (-((left r).d i:ℤ)))) ?_ ?_ k
  · intro i z lt
    rw [trace_pair s r.pos per hu hv,tr_negative s r.pos (by omega),mul_zero]
  intro i n
  let d := (left r).d i
  have coset : (idx N p (-(d:ℤ))+j)%N = 0 := by
    rw [show idx N p (-(d:ℤ)) = ((p:ℤ)-1-(i+1))*N+r.val by
      unfold d idx; rw [left_d]; ring]
    exact residue r hr _
  have h := comm_read s r.pos hp hu hv phase _ coset K cut n
  have cy := trace_pair s r.pos per hu hv ((n:ℤ)+d) (-(d:ℤ))
  rw [show (n:ℤ)+d+ -(d:ℤ) = n by ring] at cy
  rw [cy,show ∀ a b c : ℂ, -a*b- -a*c = a*(c-b) by intros; ring,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold d weight
  rw [Int.cast_neg,neg_div,distance r.pos,neg_one_mul,mul_assoc]

theorem positive_side (k : ℕ) :
    PowerSeries.coeff k (∑ m ∈ range K,
      repeats (right r).d (weight (right r) 1 m) * Z s (vSqZ V u p m v)) =
    ∑ i ∈ range k, ((i:ℂ)+1) * tr s k (revPair s p q u v ((right r).d i)) := by
  refine recover (right r).large K _ _ (fun i z =>
    ((i:ℂ)+1) * tr s z (revPair s p q u v ((right r).d i))) ?_ ?_ k
  · intro i z lt
    have h := trace_pair s r.pos per hu hv (z-((right r).d i:ℤ)) ((right r).d i)
    rw [sub_add_cancel,tr_negative s r.pos (by omega)] at h
    rw [← h,mul_zero]
  intro i n
  let d := (right r).d i
  have coset : (idx N p d+j)%N = 0 := by
    rw [show idx N p d = ((p:ℤ)-1+(i+1))*N+r.val by
      unfold d idx; rw [right_d]; ring]
    exact residue r hr _
  have h := comm_read s r.pos hp hu hv phase _ coset K cut n
  rw [← trace_pair s r.pos per hu hv,← mul_sub,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold d weight
  rw [distance r.pos,one_mul,mul_assoc]

theorem ward (B : ℕ) (tail : ∀ i : ℕ, B ≤ i → V.smul u (-2+i) v = 0) :
    Z s (circle V u v (-2) ((((p:ℤ)*N+r.val:ℤ):ℂ)/N) B) +
      ∑ m ∈ range K, thermalSeries (left r) (right r) m * Z s (vSqZ V u p m v) = 0 := by
  ext k
  simp_rw [halves,add_mul,Finset.sum_add_distrib]
  rw [map_add,circle_trace s per hu hv phase r hr B tail,map_add,
    negative_side s per hp hu hv phase r hr K cut,positive_side s per hp hu hv phase r hr K cut,
    map_zero,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  ring

#print axioms ward
end MonsterRoute.Heat
