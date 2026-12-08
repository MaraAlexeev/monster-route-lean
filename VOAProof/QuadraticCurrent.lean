import PrimaryTrace
import VOA.Modularity.ZhuRecursionClose
import Mathlib.Algebra.Lie.Killing

/-! The primary part of the square of a current. The normal product has
only three surviving terms on weight one. Two give rank-one operators,
and the middle term gives the square of the adjoint action. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

private theorem high {u v : A} (hu : u ∈ V.grading 1) (hv : v ∈ V.grading 1)
    (j : ℤ) (hj : 2 ≤ j) : V.smul u j v = 0 := by
  have t := V.smul_mem_grading hu hv j
  rwa [V.positivity _ (by omega),Submodule.mem_bot] at t

theorem square_action (u x : V.grading 1) :
    V.smul (V.smul u (-1) u) 1 x =
      V.smul u (-1) (V.smul u 1 x) + V.smul u 0 (V.smul u 0 x) +
      V.smul u (-1) (V.smul u 1 x) := by
  let N := adjointModule V
  have m : V.smul u (-1) u ∈ V.grading 2 := by simpa only [show (1:ℤ)+1-(-1)-1 = 2 by decide] using V.smul_mem_grading u.property u.property (-1)
  have t := oMod_smul_neg_one_eq_finsum_pairOp N u.property u.property x
  rw [oMod_homogeneous N m] at t
  have supp : Function.support (fun p => pairOp N u u 1 1 p x) ⊆
      (({-1,0,1} : Finset ℤ) : Set ℤ) := by
    intro p hp
    by_contra ne
    simp at ne
    apply hp
    dsimp only
    unfold pairOp
    split
    · change V.smul u p (V.smul u (1+1-p-2) x) = 0
      rw [high V u.property x.property _ (by omega),PreVertexAlgebra.smul_zero_right]
    · change V.smul u (1+1-p-2) (V.smul u p x) = 0
      rw [high V u.property x.property _ (by omega),PreVertexAlgebra.smul_zero_right]
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),← add_assoc] at t
  exact t

private theorem current_L (sr : StronglyRational V) (u : V.grading 1)
    (n : ℤ) (hn : 1 ≤ n) : V.L n u = 0 := by
  by_cases e : n = 1
  · subst n; exact sr.L_one_grading_one_eq_zero u.property
  have t := V.smul_mem_grading V.conformal_mem u.property (n+1)
  rw [V.positivity _ (by omega),Submodule.mem_bot] at t
  exact t

private theorem L_square (sr : StronglyRational V) (u : V.grading 1)
    (n : ℤ) (hn : 1 ≤ n) : V.L n (V.smul u (-1) u) = V.smul u (n-1) u := by
  have t := VHat.mode_commutator_vec V V.conformalVector u u (n+1) (-1)
  have supp : Function.support (fun j => cbz (n+1) j •
      V.smul (V.smul V.conformalVector j u) (n+1 + (-1) - j) u) ⊆
      (({0,1} : Finset ℤ) : Set ℤ) := by
    intro j hj
    by_contra ne
    simp at ne
    apply hj
    dsimp only
    by_cases neg : j < 0
    · rw [cbz_apply_neg _ neg,zero_smul]
    have z : V.smul V.conformalVector j u = 0 := by
      have e := current_L V sr u (j-1) (by omega)
      rw [V.L_def,sub_add_cancel] at e
      exact e
    rw [z,PreVertexAlgebra.smul_zero_left,smul_zero]
  have d : V.smul V.conformalVector 0 u = V.T u := by rw [V.T_eq_Lneg1]; rfl
  have w : V.smul V.conformalVector 1 u = u := by
    have e := V.L_zero_grading _ u.property
    rw [Int.cast_one,one_smul] at e
    exact e
  have z : V.smul V.conformalVector (n+1) u = 0 := current_L V sr u n hn
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_pair (by decide),
    z,PreVertexAlgebra.smul_zero_right,sub_zero,d,w,cbz_zero,one_smul,
    show n+1 + (-1) = n by omega,sub_zero,V.smul_T_apply,
    ← Int.cast_smul_eq_zsmul ℂ,show cbz (n+1) 1 = ((n+1:ℤ):ℂ) by
      rw [cbz_apply_nonneg _ zero_le_one]; simp [gBinom]] at t
  change V.smul V.conformalVector (n+1) _ = _
  rw [t]
  push_cast
  module

private theorem L_omega (charge : V.centralCharge = 24) (n : ℤ) (hn : 1 ≤ n) :
    V.L n V.conformalVector = if n = 2 then (12:ℂ) • V.vacuum else 0 := by
  have vac (k : ℤ) (hk : -1 ≤ k) : V.L k V.vacuum = 0 :=
    V.smul_vacuum_nonneg _ (show 0 ≤ k+1 by omega)
  have w : V.L (-2) V.vacuum = V.conformalVector := V.smul_vacuum_neg_one _
  have t := LinearMap.congr_fun (V.L_virasoro n (-2)) V.vacuum
  rw [LieRing.of_associative_ring_bracket,charge] at t
  simp only [LinearMap.sub_apply,End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    w,vac n (by omega),vac (n + -2) (by omega),map_zero,sub_zero,smul_zero,zero_add] at t
  rw [t]
  split
  · rename_i e
    have : n = 2 := by omega
    subst n
    norm_num
  · rename_i e
    rw [ite_eq_right (show n ≠ 2 by omega)]
    rfl

def quadratic (u : V.grading 1) (a : ℂ) := V.smul u (-1) u - (a/12) • V.conformalVector

theorem quadratic_mem (u : V.grading 1) (a : ℂ) : quadratic V u a ∈ V.grading 2 :=
  (V.grading 2).sub_mem (by simpa only [show (1:ℤ)+1-(-1)-1 = 2 by decide] using V.smul_mem_grading u.property u.property (-1))
    ((V.grading 2).smul_mem _ V.conformal_mem)

theorem quadratic_primary (sr : StronglyRational V) (charge : V.centralCharge = 24)
    (u : V.grading 1) (a : ℂ) (ha : V.smul u 1 u = a • V.vacuum)
    (n : ℤ) (hn : 1 ≤ n) : V.L n (quadratic V u a) = 0 := by
  rw [quadratic,map_sub,map_smul,L_square V sr u n hn,L_omega V charge n hn]
  by_cases e : n = 2
  · subst n
    rw [ite_eq_left rfl,show (2:ℤ)-1 = 1 by decide,ha,smul_smul,
      div_mul_cancel₀ _ (by norm_num : (12:ℂ) ≠ 0),sub_self]
  rw [ite_eq_right e,smul_zero,sub_zero]
  by_cases one : n = 1
  · subst n
    exact congrArg Subtype.val (lie_self u)
  exact high V u.property u.property _ (by omega)

#print axioms square_action
#print axioms quadratic_primary
end MonsterRoute.Canonical
