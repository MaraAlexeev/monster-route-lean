import SixthRelation

/-! Explicit vacuum descendants at central charge 24. The first two
positive Virasoro modes suffice to compare them with averaged products. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B : Type} [AddCommGroup B] [Module ℂ B] (V : VertexOperatorAlgebra B)
local notation "w" => V.conformalVector
local notation "T" => V.L (-1)
local notation "U" => V.L (-2)
local notation "R" => V.L (-3)
local notation "P" => V.L (-4)

def descendant : ℕ → B
  | 0 => (196883 : ℂ) • V.vacuum
  | 1 => 0
  | 2 => (196883/6 : ℂ) • w
  | 3 => (196883/12 : ℂ) • T w
  | 4 => (196883 : ℂ) • ((3/(71*2) : ℂ) • T (T w) + (11/852 : ℂ) • U w)
  | 5 => (196883 : ℂ) • ((2/(71*6) : ℂ) • T (T (T w)) + (11/852 : ℂ) • R w)
  | 6 => (3492/24 : ℂ) • T (T (T (T w))) + (15623/12 : ℂ) • P w +
      (1271/2 : ℂ) • R (T w) + (124 : ℂ) • U (U w)
  | _ => 0

theorem sixth_eq : sixthVector V =
    descendant V 6 + (2 : ℂ) • descendant V 5 + descendant V 4 := by
  simp only [sixthVector,descendant,smul_smul]

private theorem vacuum_L (i : ℤ) (h : -1 ≤ i) : V.L i V.vacuum = 0 :=
  (V.creation w).2 (i+1) (by omega)

private theorem write_w : w = U V.vacuum := (V.creation w).1.symm

private theorem commute_L (c : V.centralCharge = 24) (m n : ℤ) (x : B)
    (_h : (-1 ≤ m ∧ n ≤ -2) ∨ (m = -2 ∧ n = -3)) :
    V.L m (V.L n x) = V.L n (V.L m x) +
      (((m : ℂ) - n) • V.L (m+n) x +
        if m+n = 0 then (((m : ℂ)^3 - m)/12 * 24) • x else 0) := by
  have t := LinearMap.congr_fun (V.L_virasoro m n) x
  rw [LieRing.of_associative_ring_bracket,c,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    LinearMap.add_apply,LinearMap.smul_apply] at t
  apply sub_eq_iff_eq_add'.mp
  split_ifs at t ⊢ <;> exact t

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem descend_one (c : V.centralCharge = 24) (n : ℕ) (hn : 2 ≤ n) (le : n ≤ 6) :
    V.L 1 (descendant V n) = ((n : ℂ)-1) • descendant V (n-1) := by
  interval_cases n <;> norm_num [descendant,write_w V] <;>
    simp (disch := decide) only [commute_L V c,vacuum_L,map_add,map_smul,map_zero,
      Int.reduceAdd,Int.reduceNeg,Int.reduceEq,ite_false] <;>
    norm_num <;> module

theorem descend_two (c : V.centralCharge = 24) (n : ℕ) (hn : 2 ≤ n) (le : n ≤ 6) :
    V.L 2 (descendant V n) = (n : ℂ) • descendant V (n-2) := by
  interval_cases n <;> norm_num [descendant,write_w V] <;>
    simp (disch := decide) only [commute_L V c,vacuum_L,map_add,map_smul,map_zero,
      Int.reduceAdd,Int.reduceNeg,Int.reduceEq,ite_true,ite_false] <;>
    norm_num <;> module

#print axioms descend_one
#print axioms descend_two
end MonsterRoute.Canonical.ZhuTest
