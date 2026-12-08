import TwistSeparation

/-! Simultaneous matrix coefficients on the lowest spaces. A single
nonzero vector and a dual functional in each module suffice to span
all scalar tuples. Only weight-preserving modes contribute. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)
variable {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

namespace Sample
variable (s : Sample g N)

def vector : s.twist.weight s.w := ⟨s.x,s.mem⟩
theorem vector_ne : s.vector ≠ 0 := fun h => s.ne (congrArg Subtype.val h)
def functional := (Module.Projective.exists_dual_eq_one ℂ s.vector_ne).choose
def read : s.carrier →ₗ[ℂ] ℂ := s.functional.comp (internalProjTo s.twist.isInternal s.w)

theorem read_self : s.read s.x = 1 := by
  change s.functional (internalProjTo s.twist.isInternal s.w s.vector.val) = 1
  rw [internalProjTo_coe]
  exact (Module.Projective.exists_dual_eq_one ℂ s.vector_ne).choose_spec

theorem read_off (pos : 0 < N) (per : g^N = 1) {d u} (hu : u ∈ V.grading d)
    (k : ℤ) (ne : k ≠ (d-1)*N) : s.read (s.twist.YM u k s.x) = 0 := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have h : s.w + d - k/N - 1 ≠ s.w := by
    intro e
    have t : (k:ℂ)/N = d-1 := by linear_combination -e
    exact ne (by exact_mod_cast (div_eq_iff nz).mp t)
  rw [read,LinearMap.comp_apply,off_projection _ (shifts _ pos per hu s.mem k) h,map_zero]
end Sample

def tuple : P := fun i => (D i).x

def read : P →ₗ[ℂ] (I → ℂ) where
  toFun x i := (D i).read (x i)
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp

def Z (d : ℤ) : A →ₗ[ℂ] (I → ℂ) := (read D).comp (stateMap D ((d-1)*N) (tuple D))

theorem detect (pos : 0 < N) (per : g^N = 1)
    (distinct : ∀ i j, Same (D i) (D j) → i = j)
    (S : Submodule ℂ (I → ℂ)) (h : ∀ d u, u ∈ V.grading d → Z D d u ∈ S) : S = ⊤ := by
  classical
  have inc : span D (tuple D) ≤ S.comap (read D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,rfl⟩
    change read D (stateMap D k (tuple D) u) ∈ S
    apply DoubleCover.by_grade V (fun t => read D (stateMap D k (tuple D) t) ∈ S) _
      (fun _ _ a b => by rw [map_add,map_add]; exact S.add_mem a b)
    intro d v hv
    by_cases e : k = (d-1)*N
    · subst k
      exact h d v hv
    have t : read D (stateMap D k (tuple D) v) = 0 :=
      funext fun i => (D i).read_off pos per hv k e
    rw [t]; exact S.zero_mem
  have single (j : I) (a : ℂ) : Pi.single j a ∈ S := by
    obtain ⟨y,hy,e,t⟩ := separate D pos per distinct (tuple D) j (D j).ne
    have eq : a • read D y = Pi.single j a := by
      funext i
      by_cases p : i = j
      · subst i
        rw [Pi.single_eq_same,Pi.smul_apply]
        change a * (D j).read (y j) = a
        rw [e]
        exact (congrArg (a * ·) (D j).read_self).trans (mul_one a)
      rw [Pi.single_eq_of_ne p,Pi.smul_apply]
      change a • (D i).read (y i) = 0
      rw [t i p,map_zero,smul_zero]
    rw [← eq]
    exact S.smul_mem _ (inc hy)
  apply eq_top_iff.mpr
  intro x _
  have eq : (∑ i, Pi.single i (x i)) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j,Pi.single_eq_same]
    · exact fun i _ ne => Pi.single_eq_of_ne ne.symm _
    · simp
  rw [← eq]
  exact S.sum_mem fun i _ => single i _

#print axioms detect
end MonsterRoute.Fractional
