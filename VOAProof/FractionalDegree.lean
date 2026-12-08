import TwistDegree
import PhaseSpan
import VOA.Modules.Character

/-! Translation and degree for arbitrary positive denominator. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open MonsterRoute.Twist (first_two create choose_one)

def root (N : ℕ) := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) / N)

theorem primitive (h : 0 < N) : IsPrimitiveRoot (root N) N := by
  rw [root,neg_div,Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp N h.ne').inv

theorem phase_eq (g : Aut V) (N j : ℕ) :
    part g (root N ^ j) = g.twistedEigenspace N j := by
  unfold part Aut.twistedEigenspace root
  rw [← Complex.exp_nat_mul,show (j:ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I) / N) =
    -(2 * (Real.pi : ℂ) * Complex.I * j) / N by ring]

theorem split (pos : 0 < N) (per : g^N = 1) (S : Submodule ℂ A)
    (h : ∀ j, g.twistedEigenspace N j ≤ S) : S = ⊤ :=
  phases pos (primitive pos) per S (fun i => by rw [phase_eq]; exact h i)

theorem translated (pos : 0 < N) {j u} (hu : u ∈ g.twistedEigenspace N j) (k : ℤ) (x : M) :
    T.YM (V.T u) k x = -((k:ℂ)/N) • T.YM u (k-N) x := by
  have pn : 0 < (N:ℤ) := by omega
  by_cases hk : (k+j) % (N:ℤ) = 0
  · have h := T.jacobi j u hu V.vacuum x (-2) k 0 hk
    rw [finsum_eq_zero_of_forall_eq_zero,first_two] at h
    · norm_num [cbinom] at h
      rw [← create,neg_smul]
      exact eq_neg_of_add_eq_zero_left h.symm
    · intro i hi
      rw [V.smul_vacuum_nonneg _ (by omega),map_zero]
      simp
    · intro i
      by_cases hi : i < 0
      · rw [cbz_apply_neg _ hi,mul_zero,zero_smul]
      · have := mul_nonneg (le_of_not_gt hi) pn.le
        rw [T.vacuum_YM,T.vacuum_YM,ite_eq_right (by omega),ite_eq_right (by omega)]
        simp
  · have h : V.T u ∈ g.twistedEigenspace N j := by
      rw [Aut.twistedEigenspace,End.mem_eigenspace_iff] at hu ⊢
      change g u = _ at hu
      change g (V.T u) = _
      rw [← create,g.map_smul',g.map_vacuum,hu,V.smul_smul_left,create]
    rw [T.support _ _ h _ hk,T.support _ _ hu _ (by
      rw [show k-(N:ℤ)+j = k+j-N by ring,Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]
      exact hk)]
    simp

theorem translate_all (pos : 0 < N) (per : g^N = 1) (u : A) (k : ℤ) (x : M) :
    T.YM (V.T u) k x = -((k:ℂ)/N) • T.YM u (k-N) x := by
  let S : Submodule ℂ A :=
    { carrier := {v | T.YM (V.T v) k x = -((k:ℂ)/N) • T.YM v (k-N) x}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        simp only [Set.mem_ofPred_eq,map_add,Pi.add_apply,LinearMap.add_apply,smul_add] at *
        rw [hv,hw]
      smul_mem' := by
        intro c v hv
        simp only [Set.mem_ofPred_eq,map_smul,Pi.smul_apply,LinearMap.smul_apply] at *
        rw [hv,smul_comm] }
  have top := split pos per S (fun _ _ h => translated T pos h k x)
  exact (show u ∈ S by rw [top]; trivial)

theorem energy (pos : 0 < N) (u : A) (k : ℤ) (x : M) :
    T.YM V.conformalVector N (T.YM u k x) - T.YM u k (T.YM V.conformalVector N x) =
      T.YM (V.T u) (N+k) x + T.YM (V.L 0 u) k x := by
  have e : V.conformalVector ∈ g.twistedEigenspace N 0 := by
    rw [← phase_eq,pow_zero]
    exact fixed.mpr g.map_omega
  have h := T.jacobi 0 _ e u x 0 N k (by simp)
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [Int.cast_natCast,div_self nz,finsum_eq_single _ 0,first_two] at h
  · rw [V.T_eq_Lneg1]
    change _ = T.YM (V.smul V.conformalVector 0 u) _ x + T.YM (V.smul V.conformalVector 1 u) k x
    norm_num [cbinom,negOnePow,show (N:ℤ)+k-N=k by omega] at h
    exact h
  · intro i hi; rw [choose_one i hi,zero_smul]
  · intro i hi; rw [cbz_zero_left,ite_eq_right hi,mul_zero,zero_smul]

theorem weight_iff (w : ℂ) (x : M) :
    x ∈ T.weight w ↔ T.YM V.conformalVector N x = w • x := by
  refine ⟨T.L0_weight _ _,fun hx => ?_⟩
  let H := T.YM V.conformalVector N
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

theorem off_projection {w v x} (hx : x ∈ T.weight v) (ne : v ≠ w) :
    internalProjTo T.isInternal w x = 0 := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition T.weight T.isInternal
  change DirectSum.component ℂ ℂ (fun i => T.weight i) w
    (DirectSum.decomposeLinearEquiv T.weight x) = 0
  rw [show DirectSum.decomposeLinearEquiv T.weight x = DirectSum.decompose T.weight x from rfl,
    ← DirectSum.apply_eq_component]
  exact Subtype.ext (DirectSum.decompose_of_mem_ne T.weight hx ne)


theorem shifts (pos : 0 < N) (per : g^N = 1) {d u} (hu : u ∈ V.grading d)
    {w x} (hx : x ∈ T.weight w) (k : ℤ) : T.YM u k x ∈ T.weight (w + d - k/N - 1) := by
  have t := energy T pos u k x
  rw [translate_all T pos per,show (N:ℤ)+k-N=k by omega,V.L_zero_grading _ hu,
    map_smul,Pi.smul_apply,LinearMap.smul_apply,show T.YM V.conformalVector N x = w • x from T.L0_weight _ _ hx,map_smul] at t
  rw [weight_iff,sub_eq_iff_eq_add.mp t]
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  push_cast
  rw [add_div,div_self nz]
  module

def Bottom (w : ℂ) := ∀ v, T.weight v ≠ ⊥ → w.re ≤ v.re

theorem above (pos : 0 < N) (per : g^N = 1) {d u} (hu : u ∈ V.grading d) {w x}
    (low : Bottom T w) (hx : x ∈ T.weight w) (k : ℤ) (hi : (d-1)*(N:ℤ) < k) : T.YM u k x = 0 := by
  have m := shifts T pos per hu hx k
  have z : T.weight (w + d - k/N - 1) = ⊥ := by
    by_contra ne
    have t := low _ ne
    have pn : (0:ℝ) < N := by exact_mod_cast pos
    have a : ((d:ℝ)-1)*N < k := by exact_mod_cast hi
    have := (lt_div_iff₀ pn).mpr a
    rw [show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl] at t
    simp at t
    linarith
  rwa [z,Submodule.mem_bot] at m

#print axioms shifts
#print axioms above
end MonsterRoute.Fractional
