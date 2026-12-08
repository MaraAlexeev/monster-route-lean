import ReverseIterate

/-! A current shifts the mode of a charged primary by its own
index, up to a scalar common to every twisted module. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

def Charged (V : VertexOperatorAlgebra A) (v : A) : Prop :=
  ∀ u ∈ V.grading 1, (∃ c : ℂ, V.smul u 0 v = c • v) ∧
    ∀ k : ℤ, 0 < k → V.smul u k v = 0

omit [Fintype I] in
theorem shift_comm {u v : A} {j} (ph : u ∈ g.twistedEigenspace N j)
    (grade : u ∈ V.grading 1) (hv : Charged V v) (k : ℤ) :
    ∃ c : ℂ, ∀ l y, op D u k (op D v l y) - op D v l (op D u k y) = c • op D v (k+l) y := by
  obtain ⟨⟨c,eq⟩,zero⟩ := hv _ grade
  by_cases hk : (k+j)%(N:ℤ) = 0
  · refine ⟨c,fun l y => ?_⟩
    funext i
    have h := (D i).twist.jacobi j u ph v (y i) 0 k l hk
    rw [finsum_eq_single _ 0,finsum_eq_single _ 0] at h
    · norm_num [negOnePow,cbinom,eq] at h
      exact h
    · intro t ne
      rw [zero _ (by omega),map_zero]; simp
    · intro t ne
      rw [cbz_zero_left,ite_eq_right ne,mul_zero,zero_smul]
  · have z (x) : op D u k x = 0 := by funext i; simp [op,(D i).twist.support _ _ ph k hk]
    exact ⟨0,fun l y => by rw [z,z,map_zero,sub_zero,zero_smul]⟩

omit [Fintype I] in
theorem read_negative (pos : 0 < N) (per : g^N = 1) {u} (grade : u ∈ V.grading 1)
    (k : ℤ) (neg : k < 0) (y : P) : read D (op D u k y) = 0 := by
  funext i
  let s := D i
  let L := s.read.comp (s.twist.YM u k)
  have top : ⊤ ≤ LinearMap.ker L := by
    rw [← s.twist.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun w x hx => LinearMap.mem_ker.mpr ?_
    by_cases z : s.twist.weight w = ⊥
    · rw [z,Submodule.mem_bot] at hx
      rw [hx,map_zero]
    have t := s.low w z
    have p : (0:ℝ) < N := by exact_mod_cast pos
    have n : (k:ℝ) < 0 := by exact_mod_cast neg
    have ne : w + ((1:ℤ):ℂ) - (k:ℂ)/N - 1 ≠ s.w := by
      intro eq
      rw [← eq,show (k:ℂ)/N = ((k:ℝ)/N : ℝ) by push_cast; rfl] at t
      simp at t
      linarith [div_neg_of_neg_of_pos n p]
    simp only [L,LinearMap.comp_apply,Sample.read,
      off_projection _ (shifts s.twist pos per grade hx k) ne,map_zero]
  exact top (show y i ∈ ⊤ from trivial)

#print axioms shift_comm
#print axioms read_negative
end MonsterRoute.Fractional
