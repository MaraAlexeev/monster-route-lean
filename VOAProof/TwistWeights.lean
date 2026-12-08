import TwistDegree
import VOA.Modules.Character

/-! Energy eigenspaces and the ground-state truncation bound for any
involutory twisted module. -/
noncomputable section
namespace MonsterRoute.Twist
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 800000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} (T : TwistedModule g 2 M)

open DoubleCover
theorem fixed_eigen {u} (h : g u = u) : u ∈ g.twistedEigenspace 2 0 := by
  rw [Aut.twistedEigenspace,End.mem_eigenspace_iff]
  simpa using h

theorem odd_eigen {u} (h : g u = -u) : u ∈ g.twistedEigenspace 2 1 := by
  rw [Aut.twistedEigenspace,End.mem_eigenspace_iff]
  change g u = _ • u
  rw [h,show -(2 * (Real.pi : ℂ) * Complex.I * (↑(1:ℕ) : ℂ)) / (↑(2:ℕ) : ℂ) =
    -(Real.pi * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I,
    inv_neg,inv_one,neg_one_smul]

theorem translate_all (hg : g^2 = 1) (u : A) (k : ℤ) (x : M) :
    T.YM (V.T u) k x = -((k:ℂ)/2) • T.YM u (k-2) x := by
  rw [← split g u]
  simp only [map_add,Pi.add_apply,LinearMap.add_apply,smul_add,
    translated T (fixed_eigen (fixed hg u)),translated T (odd_eigen (anti hg u))]

theorem weight_iff (w : ℂ) (x : M) :
    x ∈ T.weight w ↔ T.YM V.conformalVector 2 x = w • x := by
  refine ⟨T.L0_weight _ _,fun hx => ?_⟩
  let H := T.YM V.conformalVector 2
  let R := ⨆ t, ⨆ (_ : t ≠ w), H.eigenspace t
  have inc (t) : T.weight t ≤ H.eigenspace t :=
    fun y hy => End.mem_eigenspace_iff.mpr (T.L0_weight t y hy)
  have all : ⊤ ≤ T.weight w ⊔ R := by
    rw [← T.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun t => ?_
    by_cases h : t = w
    · rw [h]; exact le_sup_left
    · exact (inc t).trans ((le_trans (le_iSup (fun _ : t ≠ w => H.eigenspace t) h)
        (le_iSup (fun s => ⨆ _ : s ≠ w, H.eigenspace s) t)).trans le_sup_right)
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (all (show x ∈ ⊤ from trivial))
  have m : b ∈ H.eigenspace w := by
    have t : x ∈ H.eigenspace w := End.mem_eigenspace_iff.mpr hx
    simpa [← eq] using (H.eigenspace w).sub_mem t (inc w ha)
  have zero := (Submodule.disjoint_def.mp (iSupIndep_def.mp H.eigenspaces_iSupIndep w)) b m hb
  rw [zero,add_zero] at eq
  exact eq ▸ ha

theorem shifts (hg : g^2 = 1) {d u} (hu : u ∈ V.grading d) {w x} (hx : x ∈ T.weight w)
    (k : ℤ) : T.YM u k x ∈ T.weight (w + d - k/2 - 1) := by
  have t := energy_comm T u k x
  rw [translate_all T hg,show 2+k-2=k by omega,V.L_zero_grading _ hu,
    map_smul,Pi.smul_apply,LinearMap.smul_apply,show T.YM V.conformalVector 2 x = w • x from T.L0_weight _ _ hx,map_smul] at t
  rw [weight_iff,sub_eq_iff_eq_add.mp t]
  push_cast
  module

def Bottom (w : ℂ) := ∀ v, T.weight v ≠ ⊥ → w.re ≤ v.re

theorem above (hg : g^2 = 1) {d u} (hu : u ∈ V.grading d) {w x} (low : Bottom T w)
    (hx : x ∈ T.weight w) (k : ℤ) (hi : 2*d-2 < k) : T.YM u k x = 0 := by
  have m := shifts T hg hu hx k
  have z : T.weight (w + d - k/2 - 1) = ⊥ := by
    by_contra ne
    have t := low _ ne
    simp at t
    have a : 2*(d:ℝ)-2 < k := by exact_mod_cast hi
    linarith
  rwa [z,Submodule.mem_bot] at m

theorem off_projection {w v x} (hx : x ∈ T.weight v) (ne : v ≠ w) :
    internalProjTo T.isInternal w x = 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition T.weight T.isInternal
  change DirectSum.component ℂ ℂ (fun i => T.weight i) w
    (DirectSum.decomposeLinearEquiv T.weight x) = 0
  rw [show DirectSum.decomposeLinearEquiv T.weight x = DirectSum.decompose T.weight x from rfl,
    ← DirectSum.apply_eq_component]
  exact Subtype.ext (DirectSum.decompose_of_mem_ne T.weight hx ne)

#print axioms shifts
#print axioms above
end MonsterRoute.Twist
