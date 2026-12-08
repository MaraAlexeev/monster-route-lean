import DoubleCover
import VOA.Core.WeakAssoc

/-! The twisted Jacobi identity determines how every fractional mode
changes energy. We derive translation first by inserting the vacuum. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)

theorem first_two {X : Type} [AddCommGroup X] (f : ℕ → X) (h : ∀ i, 2 ≤ i → f i = 0) :
    ∑ᶠ i, f i = f 0 + f 1 := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2),Finset.sum_range_succ,
    Finset.sum_range_one]
  intro i hi
  exact Finset.mem_range.mpr (lt_of_not_ge fun e => hi (h i e))

theorem create (u : A) : V.smul u (-2) V.vacuum = V.T u := by
  simp

theorem translated {j u} (hu : u ∈ g.twistedEigenspace 2 j) (k : ℤ) (x : M) :
    T.YM (V.T u) k x = -((k:ℂ)/2) • T.YM u (k-2) x := by
  by_cases hk : (k + j) % (2:ℤ) = 0
  · have h := T.jacobi j u hu V.vacuum x (-2) k 0 (by simpa using hk)
    norm_num only [Nat.cast_ofNat] at h
    rw [finsum_eq_zero_of_forall_eq_zero,first_two] at h
    · norm_num [cbinom] at h
      rw [← create]
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h.symm
    · intro i hi
      rw [V.smul_vacuum_nonneg _ (by omega),map_zero]
      simp
    · intro i
      by_cases hi : i < 0
      · rw [cbz_apply_neg _ hi,mul_zero,zero_smul]
      · rw [T.vacuum_YM,T.vacuum_YM,ite_eq_right (by norm_num; omega),ite_eq_right (by norm_num; omega)]
        simp
  · have h : V.T u ∈ g.twistedEigenspace 2 j := by
      rw [Aut.twistedEigenspace,End.mem_eigenspace_iff] at hu ⊢
      change g u = _ at hu
      change g (V.T u) = _
      rw [← create,g.map_smul',g.map_vacuum,hu,V.smul_smul_left,create]
    rw [T.support _ _ h _ (by norm_num; omega),T.support _ _ hu _ (by norm_num; omega)]
    simp

theorem choose_one (i : ℕ) (hi : 2 ≤ i) : cbinom 1 i = 0 := by
  unfold cbinom
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show 1 < i from hi)) (by norm_num),zero_div]

theorem energy_comm (u : A) (k : ℤ) (x : M) :
    T.YM V.conformalVector 2 (T.YM u k x) - T.YM u k (T.YM V.conformalVector 2 x) =
      T.YM (V.T u) (2+k) x + T.YM (V.L 0 u) k x := by
  have e : V.conformalVector ∈ g.twistedEigenspace 2 0 := by
    rw [Aut.twistedEigenspace,End.mem_eigenspace_iff]
    simpa using g.map_omega
  have h := T.jacobi 0 _ e u x 0 2 k (by decide)
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat,div_self (by norm_num : (2:ℂ) ≠ 0)] at h
  rw [finsum_eq_single _ 0,first_two] at h
  · rw [V.T_eq_Lneg1]
    change _ = T.YM (V.smul V.conformalVector 0 u) _ x + T.YM (V.smul V.conformalVector 1 u) k x
    norm_num [cbinom,negOnePow,show (2:ℤ)+k-2=k by omega] at h
    exact h
  · intro i hi; rw [choose_one i hi,zero_smul]
  · intro i hi; rw [cbz_zero_left,ite_eq_right hi,mul_zero,zero_smul]

#print axioms translated
#print axioms energy_comm
end MonsterRoute.Twist
