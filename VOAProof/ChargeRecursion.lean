/-
Portions adapted from LeanVOA, Classification/COne/LatticeReconstruction.lean.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license in LeanVOA-LICENSE.txt.
-/
import NormalizeLines

/-! The current dual to a charge gives a one-direction translation
identity even in rank 24. This lets us reuse LeanVOA's charge recursion. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module VOA.Moonshine Neighbour
open VOA.Classification.COne.LatRec
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}

namespace Frame
variable (F : Frame V)
local notation "D" => Dual ℂ (V.grading 1)

def current (χ : D) : V.grading 1 :=
  (2:ℂ)⁻¹ • ∑ i, (χ (F.d i) • F.b i + χ (F.b i) • F.d i)

theorem evaluate (χ ψ : D) : ψ (F.current χ) = F.innerCharge χ ψ := by
  simp only [current,innerCharge,normSq,map_smul,map_sum,map_add,smul_eq_mul,
    LinearMap.add_apply,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pair_translation {x : A} {χ : D} (hx : Highest V χ x)
    (u v : V.grading 1) :
    V.smul (V.smul u (-1) v) 0 x =
      χ v • V.smul u (-1) x + χ u • V.smul v (-1) x := by
  rw [VOA.VertexOperatorAlgebra.mode_iterate V u v (-1) 0 x]
  rw [finsum_eq_single _ 0 (fun i hi => by
    rw [hx.kill v _ (by omega),V.smul_zero_right,hx.kill u _ (by omega),
      V.smul_zero_right,smul_zero,sub_zero,smul_zero])]
  simp only [pow_zero,gBinom,Finset.range_zero,Finset.prod_empty,Nat.factorial_zero,
    Nat.cast_one,div_one,mul_one,one_smul,Nat.cast_zero,sub_zero,add_zero,hx.eig,V.smul_smul_right]
  rw [show ((-1 : ℂ) ^ (-1 : ℤ)) = -1 by norm_num,neg_one_smul,sub_neg_eq_add]

variable (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)

include sr hol c in
theorem translate {x : A} {χ : D} (hx : Highest V χ x) :
    V.smul x (-2) V.vacuum = V.smul (F.current χ) (-1) x := by
  have hc := creation_pow V x 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,inv_one,one_smul] at hc
  rw [show (-1 - 1 : ℤ) = -2 by norm_num] at hc
  have t : V.T x = V.smul V.conformalVector 0 x := by rw [V.T_eq_Lneg1]; rfl
  let g : A →ₗ[ℂ] A :=
    { toFun := fun a => V.smul a 0 x
      map_add' := fun _ _ => V.smul_add_left _ _ _ _
      map_smul' := fun _ _ => V.smul_smul_left _ _ _ _ }
  let f : V.grading 1 →ₗ[ℂ] A :=
    { toFun := fun a => V.smul a (-1) x
      map_add' := fun _ _ => V.smul_add_left _ _ _ _
      map_smul' := fun _ _ => V.smul_smul_left _ _ _ _ }
  have h := congrArg g (F.sugawara sr hol c)
  rw [casimir,map_sum,map_smul] at h
  rw [hc,t]
  change g V.conformalVector = f (F.current χ)
  rw [current,map_smul,map_sum]
  rw [← inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0) (g V.conformalVector),← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add,map_smul,map_smul]
  exact pair_translation hx _ _

variable {F sr}
namespace LeechLines
variable {e : leech.carrier ≃ₗ[ℤ] ↥(F.chargeGroup sr)} (l : F.LeechLines sr e)
    (iso : ∀ x y, F.gram sr hol c (e x) (e y) = leech.form x y)

include iso in
theorem eigen (x y) : IsVacE V (F.current (e x).val) (leech.form x y) (l.v y) := by
  refine ⟨(l.high y).kill _,?_⟩
  rw [(l.high y).eig,F.evaluate,← F.gram_cast sr hol c,iso]

include iso in
/-- Starting just below the leading product, the scalar on the left
runs through 1, 2, 3, ... . All terms on the right have higher mode. -/
theorem recursion (x y) (n : ℤ) :
    (-(n : ℂ) - (leech.form x y : ℂ)) • V.smul (l.v x) (n-1) (l.v y) =
      ∑ᶠ i : ℤ, if 0 ≤ i then V.smul (F.current (e x).val) (-1-i)
        (V.smul (l.v x) (n+i) (l.v y)) else 0 := by
  have h := l.eigen hol c iso x y
  have tr : V.smul (l.v x) (-2) V.vacuum = (1:ℂ) • V.smul (F.current (e x).val) (-1) (l.v x) :=
    by rw [one_smul,F.translate sr hol c (l.high x)]
  have t := chg_recursion (adjointWeakModule V) tr (l.v y) h.pos _ h.zero n
  rw [one_mul,one_smul] at t
  exact t
end LeechLines
end Frame
#print axioms Frame.translate
#print axioms Frame.LeechLines.recursion
end MonsterRoute.Canonical
