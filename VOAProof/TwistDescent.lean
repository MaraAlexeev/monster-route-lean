import BottomReadings
import VOA.Modularity.C2GradedVanishing
import VOA.Modules.FiniteGenerationProof

/-! The joint ground readings of a C₂ product are linear combinations
of readings at strictly smaller weights, uniformly in the modules. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)
variable {I : Type} (D : I → Sample g N)
local notation "P" => Tuple D

theorem next_index (pos : 0 < N) (a : ℤ) (j : ℕ) :
    ∃ k : ℤ, (k+j)%(N:ℤ) = 0 ∧ (a-1)*N < k ∧ k ≤ a*N := by
  have pn : 0 < (N:ℤ) := by omega
  let r := (j:ℤ) % N
  have lo : 0 ≤ r := Int.emod_nonneg _ pn.ne'
  have hi : r < N := Int.emod_lt_of_pos _ pn
  refine ⟨a*N-r,?_,by rw [sub_mul,one_mul]; omega,by omega⟩
  rw [show a*(N:ℤ)-r+j = a*N+((j:ℤ)-r) by ring,Int.add_emod,Int.mul_emod_left,zero_add,
    Int.emod_emod,Int.sub_emod,show r%(N:ℤ) = r from Int.emod_eq_of_lt lo hi]
  simp [r]

theorem lower_phase (pos : 0 < N) (per : g^N = 1) {a b : ℤ} {u v : A}
    (hu : u ∈ V.grading a) (hv : v ∈ V.grading b) {j} (phase : u ∈ g.twistedEigenspace N j)
    (S : Submodule ℂ (I → ℂ)) (small : ∀ d < a+b+1, ∀ x ∈ V.grading d, Z D d x ∈ S) :
    Z D (a+b+1) (V.smul u (-2) v) ∈ S := by
  obtain ⟨k,hk,lo,hi⟩ := next_index pos a j
  let l := (a+b)*N-k
  have big : (b-1)*(N:ℤ) < l := by unfold l; rw [add_mul,sub_mul,one_mul]; omega
  obtain ⟨K,cut⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  let t := K.toNat + 3
  let f := fun i : ℕ => cbinom ((k:ℂ)/N) i • Z D (a+b+1-i) (V.smul u (-2+i) v)
  have eq : ∑ i ∈ Finset.range t, f i = 0 := by
    funext r
    let s := D r
    have h := s.twist.jacobi j _ phase v s.x (-2) k l hk
    rw [finsum_eq_zero_of_forall_eq_zero,finsum_eq_sum_of_support_subset _ (s := Finset.range t)] at h
    · have e := congrArg s.read h.symm
      rw [map_sum,map_zero] at e
      rw [Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      rw [map_smul]
      change cbinom ((k:ℂ)/N) i • s.read (s.twist.YM (V.smul u (-2+i) v) ((a+b+1-i-1)*N) s.x) = _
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
      rw [above s.twist pos per hv s.low s.mem _ (by omega),
        above s.twist pos per hu s.low s.mem _ (by omega)]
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

theorem lower (pos : 0 < N) (per : g^N = 1) {d : ℤ}
    (S : Submodule ℂ (I → ℂ)) (small : ∀ k < d, ∀ x ∈ V.grading k, Z D k x ∈ S)
    (x : A) (h : x ∈ O₂ V ⊓ V.grading d) : Z D d x ∈ S := by
  have inc : Submodule.span ℂ (O₂homGenDeg V d) ≤ S.comap (Z D d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,u,v,hu,hv,rfl,rfl⟩
    let f : A →ₗ[ℂ] A :=
      { toFun := fun t => V.smul (piHom V a t) (-2) v
        map_add' := by intros; rw [map_add,V.smul_add_left]
        map_smul' := by intros; rw [map_smul,V.smul_smul_left]; rfl }
    have top := split pos per (S.comap ((Z D (a+b+1)).comp f)) (by
      intro j y hy
      have e : piHom V a y ∈ g.twistedEigenspace N j := by
        rw [← phase_eq,mem] at hy ⊢
        rw [Aut.map_piHom,hy,map_smul]
      exact lower_phase D pos per (piHom_mem V a y) hv e S small)
    have m : Z D (a+b+1) (V.smul (piHom V a u) (-2) v) ∈ S :=
      (show u ∈ S.comap ((Z D (a+b+1)).comp f) by rw [top]; trivial)
    rwa [piHom_of_mem V hu] at m
  exact inc (O₂_inf_grading_le_span_deg V d h)

#print axioms lower
end MonsterRoute.Fractional
