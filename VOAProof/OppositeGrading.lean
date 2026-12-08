import OppositeField
import DoubleCover

/-! Truncation, vacuum and conformal grading for the inverse twist. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

open Fractional
variable {g : Aut V} {n : ℕ} (T : TwistedModule g n M)

variable [NeZero n]

theorem dual_induct (Q : RestrictedDual R → Prop)
    (one : ∀ w f, f ∈ RestrictedDual.weight R w → Q f)
    (add : ∀ f h, Q f → Q h → Q (f+h)) (f) : Q f := by
  have all : f ∈ ⨆ w, RestrictedDual.weight R w := by
    rw [show (⨆ w, RestrictedDual.weight R w) = ⊤ from
      (contragredientModule R).isInternal.submodule_iSup_eq_top]
    trivial
  exact Submodule.iSup_induction _ (motive := Q) all one
    (one 0 0 (Submodule.zero_mem _)) add

theorem truncation : Column.Trunc (field R T) := by
  intro u f
  refine DoubleCover.by_grade V (fun u => ∃ K : ℤ, ∀ k ≥ K, field R T u k f = 0) ?_ ?_ u
  · intro p y dy
    refine dual_induct R (fun h => ∃ K : ℤ, ∀ k ≥ K, field R T y k h = 0) ?_ ?_ f
    · intro w h wh
      obtain ⟨B,hB⟩ := (contragredientModule R).boundedBelow
      obtain ⟨K,hK⟩ := exists_int_gt ((w.re-1+p-B)*(n:ℝ))
      refine ⟨K,fun k hk => ?_⟩
      rw [field_grade R T dy]
      have t := trans_weight R (shift n p k) (backwardMode T p k y) wh
      change _ ∈ (contragredientModule R).weight _ at t
      by_contra ne
      have b := hB _ (fun bot => ne (by rwa [bot,Submodule.mem_bot] at t))
      have nn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
      have a : w.re-1+p-B < (k:ℝ)/n :=
        (lt_div_iff₀ nn).mpr (lt_of_lt_of_le hK (by exact_mod_cast hk))
      rw [show shift n p k = (((k:ℝ)/n+1-p:ℝ):ℂ) by unfold shift;push_cast;rfl,
        Complex.sub_re,Complex.ofReal_re] at b
      linarith
    rintro _ _ ⟨a,h⟩ ⟨b,t⟩
    exact ⟨max a b,fun k hk => by rw [map_add,h k (by omega),t k (by omega),add_zero]⟩
  rintro _ _ ⟨a,h⟩ ⟨b,t⟩
  exact ⟨max a b,fun k hk => by
    rw [map_add,Pi.add_apply,LinearMap.add_apply,h k (by omega),t k (by omega),add_zero]⟩

theorem vacuum (per : g^n = 1) (wt : R.weight = T.weight) (k : ℤ) :
    field R T V.vacuum k = if k = -(n:ℤ) then 1 else 0 := by
  apply LinearMap.ext
  intro f
  apply separates R
  intro x
  rw [adjoint R T per wt _ _ V.vacuum_mem k 1 (by decide),sum_range_one,
    show H V 0 V.vacuum = V.vacuum by simp [H],T.vacuum_YM,
    show idx n 0 k 0 = -2*(n:ℤ)-k by unfold idx;push_cast;ring]
  by_cases h : k = -(n:ℤ)
  · rw [ite_eq_left (by omega),ite_eq_left h];simp [negOnePow]
  rw [ite_eq_right (by omega),ite_eq_right h];simp [negOnePow]

theorem energy_pair (per : g^n = 1) (wt : R.weight = T.weight)
    (f : RestrictedDual R) (z : ℂ) (x : M) (hx : x ∈ R.weight z) :
    pair R (field R T V.conformalVector n f) x = z * pair R f x := by
  rw [adjoint R T per wt _ _ V.conformal_mem _ 3 (by decide),sum_eq_single 0]
  · rw [show H V 0 V.conformalVector = V.conformalVector by simp [H],
      show idx n 2 n 0 = n by unfold idx;push_cast;ring,
      show negOnePow 2 = 1 by norm_num [negOnePow],one_mul,
      T.L0_weight z x (by rwa [← wt]),map_smul,smul_eq_mul]
  · intro i _ hi
    cases i with
    | zero => contradiction
    | succ i => simp [H,L_one_pow_succ_conformalVector]
  simp

theorem energy (per : g^n = 1) (wt : R.weight = T.weight) (w : ℂ) (f)
    (hf : f ∈ RestrictedDual.weight R w) :
    field R T V.conformalVector n f = w • f := by
  obtain ⟨a,rfl⟩ := hf
  apply separates R
  intro x
  have all : x ∈ ⨆ z, R.weight z := by rw [R.isInternal.submodule_iSup_eq_top];trivial
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine Submodule.iSup_induction R.weight
    (motive := fun y => pair R (field R T V.conformalVector n (injAt R w a)) y =
      w * pair R (injAt R w a) y) all ?_ (by simp) (by intro x y h t;rw [map_add,map_add,h,t,mul_add])
  intro z y hy
  rw [energy_pair R T per wt _ z y hy]
  by_cases h : w = z
  · rw [← h]
  rw [off R a hy h,mul_zero,mul_zero]

#print axioms truncation
#print axioms energy
end MonsterRoute.Opposite
end
