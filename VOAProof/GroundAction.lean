import TwistDescent

/-! Matrix version of the C₂ descent. Keep the entire image of
each ground vector, so one can later take any combination of
matrix entries, including the normalized trace. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ}
    {I : Type} (D : I → Sample g N)
local notation "P" => Tuple D
def groundAction (c : Tuple D) (d : ℤ) : A →ₗ[ℂ] Tuple D := stateMap D ((d-1)*N) c

variable (c : Tuple D) (bottom : ∀ i, c i ∈ (D i).twist.weight (D i).w)

include bottom
theorem action_phase (pos : 0 < N) (per : g^N = 1) {a b : ℤ} {u v : A}
    (hu : u ∈ V.grading a) (hv : v ∈ V.grading b) {j} (phase : u ∈ g.twistedEigenspace N j)
    (S : Submodule ℂ P) (small : ∀ d < a+b+1, ∀ x ∈ V.grading d, groundAction D c d x ∈ S) :
    groundAction D c (a+b+1) (V.smul u (-2) v) ∈ S := by
  obtain ⟨k,hk,lo,hi⟩ := next_index pos a j
  let l := (a+b)*N-k
  have big : (b-1)*(N:ℤ) < l := by unfold l; rw [add_mul,sub_mul,one_mul]; omega
  obtain ⟨K,cut⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let t := K.toNat + 3
  let f := fun i : ℕ => cbinom ((k:ℂ)/N) i • groundAction D c (a+b+1-i) (V.smul u (-2+i) v)
  have eq : ∑ i ∈ Finset.range t, f i = 0 := by
    funext r
    let s := D r
    have h := s.twist.jacobi j _ phase v (c r) (-2) k l hk
    rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_sum_of_support_subset _ (s := Finset.range t)] at h
    · have e := h.symm
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      change cbinom ((k:ℂ)/N) i • s.twist.YM (V.smul u (-2+i) v) ((a+b+1-i-1)*N) (c r) = _
      rw [show (a+b+1-(i:ℤ)-1)*N = k+l-i*N by unfold l; ring]
    · intro i h
      by_contra e
      have ge : t ≤ i := by simpa using e
      have z := cut (-2+i) (by unfold t at ge; omega)
      exact h (by simp [z])
    · intro i
      by_cases e : i < 0
      · rw [cbz_apply_neg _ e,mul_zero,zero_smul]
      have nz := mul_nonneg (le_of_not_gt e) (Int.natCast_nonneg N)
      rw [above s.twist pos per hv s.low (bottom r) _ (by omega),
        above s.twist pos per hu s.low (bottom r) _ (by omega)]
      simp
  have inz : 0 ∈ Finset.range t := by simp [t]
  rw [← Finset.add_sum_erase _ _ inz] at eq
  have rest := S.sum_mem (t := (Finset.range t).erase 0) (f := f) (by
    intro i hi
    have ne := (Finset.mem_erase.mp hi).1
    refine S.smul_mem _ (small _ (by omega) _ ?_)
    convert V.smul_mem_grading hu hv (-2+i) using 2
    ring)
  have first : f 0 ∈ S := (eq_neg_of_add_eq_zero_left eq).symm ▸ S.neg_mem rest
  simpa [f,cbinom] using first

theorem action_lower (pos : 0 < N) (per : g^N = 1) {d : ℤ}
    (S : Submodule ℂ P) (small : ∀ k < d, ∀ x ∈ V.grading k, groundAction D c k x ∈ S)
    (x : A) (h : x ∈ O₂ V ⊓ V.grading d) : groundAction D c d x ∈ S := by
  have inc : Submodule.span ℂ (O₂homGenDeg V d) ≤ S.comap (groundAction D c d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,u,v,hu,hv,rfl,rfl⟩
    let f : A →ₗ[ℂ] A :=
      { toFun := fun t => V.smul (piHom V a t) (-2) v
        map_add' := by intros; rw [map_add,V.smul_add_left]
        map_smul' := by intros; rw [map_smul,V.smul_smul_left]; rfl }
    have top := split pos per (S.comap ((groundAction D c (a+b+1)).comp f)) (by
      intro j y hy
      have e : piHom V a y ∈ g.twistedEigenspace N j := by
        rw [← phase_eq,mem] at hy ⊢
        rw [Aut.map_piHom,hy,map_smul]
      exact action_phase D c bottom pos per (piHom_mem V a y) hv e S small)
    have m : groundAction D c (a+b+1) (V.smul (piHom V a u) (-2) v) ∈ S :=
      (show u ∈ S.comap ((groundAction D c (a+b+1)).comp f) by rw [top]; trivial)
    rwa [piHom_of_mem V hu] at m
  exact inc (O₂_inf_grading_le_span_deg V d h)

theorem action_cut (pos : 0 < N) (per : g^N = 1) {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → V.grading d ≤ O₂ V)
    (S : Submodule ℂ P)
    (small : ∀ d : ℤ, 0 ≤ d → d < K → ∀ x ∈ V.grading d, groundAction D c d x ∈ S)
    (d : ℤ) : ∀ x ∈ V.grading d, groundAction D c d x ∈ S := by
  induction d using WellFounded.induction (measure fun i : ℤ => (i+1).toNat).wf with
  | h d ih =>
    intro x hx
    by_cases neg : d < 0
    · rw [V.positivity _ neg,Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact S.zero_mem
    by_cases big : (K:ℤ) ≤ d
    · exact action_lower D c bottom pos per S
        (fun i hi => ih i (show (i+1).toNat < (d+1).toNat by omega)) x ⟨cut d big hx,hx⟩
    exact small d (by omega) (by omega) x hx

#print axioms action_cut
end MonsterRoute.Fractional
