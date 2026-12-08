import OddTorsion
import VOA.Modularity.C2GradedVanishing

/-! High odd states are translations modulo the relative relations.
A uniform_of_control torsion_of_control bound on a single graded piece therefore suffices. -/
noncomputable section
namespace MonsterRoute.Parity
open VOA VOA.VertexOperatorAlgebra Module
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A} {g : Aut V}

local notation "D" => V.toPreVertexAlgebra.T

theorem aut_rel {v} (hv : v ∈ rel g) : g v ∈ rel g := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact (rel g).add_mem a b
  | smul c _ _ a => rw [map_smul]; exact (rel g).smul_mem c a
  | mem _ h =>
    obtain ⟨a,b,p,q,i,ha,hb,fix,lo,rfl⟩ := h
    rw [g.map_smul',fix]
    exact Submodule.subset_span ⟨a,g b,p,q,i,ha,g.map_grading hb,fix,lo,rfl⟩

theorem odd_reduction_of_control (p : Control g) {v} (hv : v ∈ O₂ V) :
    v - g v ∈ rel g ⊔ LinearMap.range D := by
  let S := rel g ⊔ LinearMap.range D
  change _ ∈ S
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,add_sub_add_comm]; exact S.add_mem a b
  | smul c _ _ a => rw [map_smul,← smul_sub]; exact S.smul_mem c a
  | mem _ h =>
    obtain ⟨a,b,rfl⟩ := h
    have m : V.smul (a+g a) (-2) b ∈ S :=
      Submodule.mem_sup_left (rel_mode p.sq _ (by rw [map_add,p.sq,add_comm]) _ _ le_rfl)
    have t : V.smul (g a) (-2) (b+g b) ∈ S := by
      rw [V.skew_mode]
      have fin := skew_support_finite V (g a) (b+g b) (-(-2:ℤ)-1)
      rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset) (fun _ h => fin.mem_toFinset.mpr h)]
      apply S.sum_mem
      intro j _
      apply S.smul_mem
      apply S.smul_mem
      cases j with
      | zero =>
        rw [pow_zero,End.one_apply,Y_apply_eq_smul,show -(-(-2:ℤ)-1-((0:ℕ):ℤ))-1 = -2 by norm_num]
        exact Submodule.mem_sup_left (rel_mode p.sq _ (by rw [map_add,p.sq,add_comm]) _ _ le_rfl)
      | succ j =>
        rw [pow_succ',End.mul_apply]
        exact Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
    rw [PreVertexAlgebra.smul_add_left] at m
    rw [PreVertexAlgebra.smul_add_right] at t
    rw [g.map_smul']
    convert S.sub_mem m t using 1
    abel

theorem half_mem {S : Submodule ℂ A} {x : A} (h : x+x ∈ S) : x ∈ S := by
  rw [← two_smul ℂ] at h
  simpa only [inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)] using S.smul_mem (2:ℂ)⁻¹ h

theorem odd_bound_of_control (p : Control g) (finite : C2Cofinite V) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ v ∈ V.grading n, g v = -v → v ∈ rel g := by
  obtain ⟨m,hm⟩ := exists_grading_le_O₂ V finite
  obtain ⟨k,hk⟩ := uniform_of_control p m
  have step (n : ℤ) (big : m ≤ n) (v) (hv : v ∈ V.grading n) (odd : g v = -v) :
      ∃ y ∈ V.grading (n-1), g y = -y ∧ v + v + (v + v) - D y ∈ rel g := by
    obtain ⟨a,ha,_,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (odd_reduction_of_control p (hm n big hv))
    have t := congrArg (piHom V n) e
    rw [odd,sub_neg_eq_add,map_add,map_add,piHom_of_mem V hv,project_D] at t
    let b := piHom V (n-1) w
    have hb := piHom_mem V (n-1) w
    have r : v+v-D b ∈ rel g := by
      rw [← t,add_sub_cancel_right]
      exact project_rel ha n
    refine ⟨b-g b,(V.grading _).sub_mem hb (g.map_grading hb),by rw [map_sub,p.sq,neg_sub],?_⟩
    have s := aut_rel r
    rw [map_sub,map_add,odd,aut_D] at s
    rw [map_sub]
    convert (rel g).sub_mem r s using 1
    abel
  have descend (d : ℕ) : ∀ v ∈ V.grading (m+d:ℤ), g v = -v →
      ∀ l : ℕ, k ≤ l+d → (D ^ l) v ∈ rel g := by
    induction d with
    | zero =>
      intro v hv odd l le
      simp only [Nat.cast_zero,add_zero] at hv
      have t := hk v hv
      rw [odd,sub_neg_eq_add,map_add] at t
      have a : k ≤ l := by omega
      rw [← Nat.sub_add_cancel a,pow_add,End.mul_apply]
      exact D_pow_rel (half_mem t) _
    | succ d ih =>
      intro v hv odd l le
      obtain ⟨y,hy,oy,r⟩ := step _ (by omega) v hv odd
      rw [show (m:ℤ)+((d+1:ℕ):ℤ)-1 = m+d by omega] at hy
      have t := ih y hy oy (l+1) (by omega)
      rw [pow_succ,End.mul_apply] at t
      have u := (rel g).add_mem (D_pow_rel r l) t
      rw [map_sub,sub_add_cancel,map_add,map_add] at u
      exact half_mem (half_mem u)
  refine ⟨m+k,fun n big v hv odd => ?_⟩
  have e : n = m + ((n-m).toNat : ℤ) := by omega
  rw [e] at hv
  simpa using descend (n-m).toNat v hv odd 0 (by omega)

theorem odd_reduction (p : Pair g) {v} (hv : v ∈ O₂ V) :
    v - g v ∈ rel g ⊔ LinearMap.range D :=
  odd_reduction_of_control p.controls hv

theorem odd_bound (p : Pair g) (finite : C2Cofinite V) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∀ v ∈ V.grading n, g v = -v → v ∈ rel g :=
  odd_bound_of_control p.controls finite

#print axioms odd_bound
end MonsterRoute.Parity
