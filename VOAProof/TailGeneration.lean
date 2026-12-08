import OneIntertwiner
import TailControl
import TailFinite

/-! The primitive phase is finitely generated under translation modulo
the relative relations. Work against all annihilating functionals at
once so the grade cutoff is independent of the functional. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products Parity
set_option maxHeartbeats 1700000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} {a : ℂ}
local notation "D" => V.toPreVertexAlgebra.T

theorem reverse_kill (pos : 0 < n) (per : g^n = 1) (f : Dual ℂ A)
    (old : ∀ y ∈ rel g, f y = 0) (der : ∀ y, f (D y) = 0)
    (u x : A) (hx : g x = x) (m : ℤ) (l : m ≤ -2) : f (V.smul u m x) = 0 := by
  rw [V.skew_mode,map_finsum f (skew_support_finite V u x (-m-1))]
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  rw [map_smul,map_smul]
  cases j with
  | zero =>
    rw [pow_zero,End.one_apply,Nat.cast_zero,sub_zero,Y_apply_eq_smul,
      show -(-m-1)-1 = m by ring,old _ (old_mode pos per hx _ _ l),smul_zero,smul_zero]
  | succ j => rw [pow_succ',End.mul_apply,der,smul_zero,smul_zero]

def relative (g : Aut V) : Submodule ℂ A := rel g ⊔ LinearMap.range D

theorem generated (simple : V.IsSimple) (finite : C2Cofinite V)
    (pos : 0 < n) (per : g^n = 1) (pr : IsPrimitiveRoot a n) :
    ∃ N : ℕ, ∀ d : ℤ, N ≤ d → ∀ v ∈ V.grading d, v ∈ part g a → v ∈ relative g := by
  by_cases live : ∃ y ∈ part g a, y ≠ 0
  swap
  · push Not at live
    exact ⟨0,fun _ _ _ _ h => live _ h ▸ (relative g).zero_mem⟩
  obtain ⟨y,hy,ne⟩ := live
  have nz := pr.ne_zero pos.ne'
  let S := {F : Dual ℂ A | ∃ f : Dual ℂ A, (∀ x ∈ relative g, f x = 0) ∧ F = f.comp (avg g n a)}
  have first : part g a ≤ space V S 0 := by
    intro u hu
    refine ⟨-2,?_⟩
    rintro _ ⟨f,h,rfl⟩ m l x
    rw [zero _ (mode_ends _ _ _ _),Nat.cast_zero,add_zero,LinearMap.comp_apply,avg_input nz hu]
    exact reverse_kill pos per f (fun _ t => h _ (Submodule.mem_sup_left t))
      (fun z => h _ (Submodule.mem_sup_right ⟨z,rfl⟩)) u _
      (fixed.mp (avg_mem per one_ne_zero (one_pow n) x)) m l
  have all : space V S 0 = ⊤ := by
    apply phases pos pr per
    intro i
    by_cases t : 0 < i
    · simpa using propagate simple pos per nz pr.pow_eq_one hy ne first i t
    rw [show i = 0 by omega,pow_zero]
    intro u hu
    refine ⟨-2,?_⟩
    rintro _ ⟨f,h,rfl⟩ m l x
    rw [zero _ (mode_ends _ _ _ _),Nat.cast_zero,add_zero,LinearMap.comp_apply,
      avg_act _ _ _ (fixed.mp hu)]
    exact h _ (Submodule.mem_sup_left (old_mode pos per (fixed.mp hu) _ _ l))
  obtain ⟨N,z⟩ := uniform finite all
  refine ⟨N,fun d l v m p => ?_⟩
  by_contra no
  let K := relative g
  obtain ⟨q,h⟩ := Module.Projective.exists_dual_eq_one ℂ (show K.mkQ v ≠ 0 by simpa using no)
  let f := q.comp K.mkQ
  have kill (x) (t : x ∈ K) : f x = 0 := by
    rw [show f x = q (K.mkQ x) from rfl,show K.mkQ x = 0 by simpa using t,map_zero]
  have e := z d l v m _ ⟨f,kill,rfl⟩
  rw [LinearMap.comp_apply,avg_self pos nz p] at e
  exact one_ne_zero (h.symm.trans e)

#print axioms generated
end MonsterRoute.CyclicFinite
