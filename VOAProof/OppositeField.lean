import DualShift
import OppositeIterate
import FractionalDegree

/-! A twisted field on the graded dual. The ordinary module is used
only to supply the graded vector space and its restricted dual. -/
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

def shift (n : ℕ) (p k : ℤ) : ℂ := (k:ℂ)/n+1-p

def backwardMode (p k : ℤ) : A →ₗ[ℂ] End ℂ M where
  toFun u := negOnePow p • ∑ a ∈ range (p.toNat+1), T.YM (H V a u) (idx n p k a)
  map_add' := by intro u v; simp [sum_add_distrib,smul_add]
  map_smul' := by
    intro c u
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,← smul_sum]
    exact smul_comm _ _ _

def family (k p : ℤ) : V.grading p →ₗ[ℂ] End ℂ (RestrictedDual R) :=
  (transposeLinear R (shift n p k)).comp ((backwardMode T p k).comp (V.grading p).subtype)

def atMode (k : ℤ) : A →ₗ[ℂ] End ℂ (RestrictedDual R) :=
  letI := DirectSum.IsInternal.chooseDecomposition V.grading V.isInternal
  (DFinsupp.lsum ℂ (family R T k)).comp (DirectSum.decomposeLinearEquiv V.grading).toLinearMap

def field : A →ₗ[ℂ] ℤ → End ℂ (RestrictedDual R) where
  toFun u k := atMode R T k u
  map_add' := by intros; funext k; exact map_add _ _ _
  map_smul' := by intros; funext k; exact map_smul _ _ _

theorem field_grade (hu : u ∈ V.grading p) (k : ℤ) :
    field R T u k = transpose R (shift n p k) (backwardMode T p k u) := by
  let _ := DirectSum.IsInternal.chooseDecomposition V.grading V.isInternal
  change DFinsupp.lsum ℂ (family R T k) (DirectSum.decompose V.grading u) = family R T k p ⟨u,hu⟩
  rw [DirectSum.decompose_of_mem V.grading hu]
  exact DFinsupp.lsum_single ℂ (family R T k) _ _

theorem shift_mode [NeZero n] (per : g^n = 1) (hu : u ∈ V.grading p) (k : ℤ)
    (w : ℂ) (x : M) (hx : x ∈ T.weight w) :
    backwardMode T p k u x ∈ T.weight (w+shift n p k) := by
  simp only [backwardMode,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun a _ => ?_
  have h := shifts T (NeZero.pos n) per (grade hu a) hx (idx n p k a)
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rwa [show w+((p-a:ℤ):ℂ)-(idx n p k a:ℂ)/n-1 = w+shift n p k by
    unfold shift idx;push_cast;field_simp;ring] at h

theorem backward_box (hu : u ∈ V.grading p) (k : ℤ) (D : ℕ) (dp : p < D) :
    backwardMode T p k u =
      negOnePow p • ∑ a ∈ range D, T.YM (H V a u) (idx n p k a) := by
  simp only [backwardMode,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  have step (b c : ℕ) (le : b ≤ c) (lt : p < b) :
      (∑ a ∈ range b, T.YM (H V a u) (idx n p k a)) =
        ∑ a ∈ range c, T.YM (H V a u) (idx n p k a) := by
    refine sum_subset (range_mono le) fun a _ h => ?_
    rw [mem_range] at h
    simp [high hu (a := a) (by omega)]
  rcases le_total (p.toNat+1) D with e|e
  · exact step _ _ e (by omega)
  exact (step _ _ e dp).symm

theorem adjoint [NeZero n] (per : g^n = 1) (wt : R.weight = T.weight) :
    Adjoint V n T.YM (field R T) (pair R) := by
  intro p u hu k D dp f x
  rw [field_grade R T hu,transpose_pair R _ _ (by rw [wt];exact shift_mode T per hu k),
    backward_box T hu k D dp,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,smul_eq_mul]

#print axioms adjoint
end MonsterRoute.Opposite
end
