import VOA.Modules.ContragredientClose
import CrossBinomial

/-! Inverting a local coordinate in a twisted module. We first expand
the divided powers of L₁ on a collision, keeping its total degree. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

def H (V : VertexOperatorAlgebra A) (a : ℕ) : End ℂ A :=
  (a.factorial:ℂ)⁻¹ • V.L 1 ^ a

theorem grade (hu : u ∈ V.grading p) (a : ℕ) : H V a u ∈ V.grading (p-a) :=
  (V.grading _).smul_mem _ (V.L_one_pow_mem hu a)

theorem high (hu : u ∈ V.grading p) {a : ℕ} (h : p < a) : H V a u = 0 := by
  rw [H,LinearMap.smul_apply,V.L_one_pow_eq_zero hu (by omega),smul_zero]

theorem collision_zero (hu : u ∈ V.grading p) (hv : v ∈ V.grading q)
    (a b : ℕ) (s : ℤ) (lt : p+q-s-1 < (a:ℤ)+b) :
    V.smul (H V a u) s (H V b v) = 0 := by
  have h := V.smul_mem_grading (grade hu a) (grade hv b) s
  rw [V.positivity _ (by omega),Submodule.mem_bot] at h
  exact h

private theorem coeff (p s : ℤ) {t d a : ℕ} (hd : d ≤ t) (ha : a ≤ d) :
    (t.factorial:ℂ)⁻¹ * ((t.choose d:ℂ) * K p s d a) =
    cbinom (2*p-s-2-a) (d-a) * (a.factorial:ℂ)⁻¹ * ((t-d).factorial:ℂ)⁻¹ := by
  have f : (t.choose d:ℂ) * d.factorial * (t-d).factorial = t.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd
  have g := K_closed p s d a ha
  change _ = _ * cbinom ((2*p-s-2-(a:ℤ) : ℤ):ℂ) _ at g
  push_cast at g
  have nz (m : ℕ) : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [nz]
  rw [← f]
  linear_combination (t.choose d:ℂ) * (t-d).factorial * g

theorem collision (hu : u ∈ V.grading p) (v : A) (s : ℤ) (t : ℕ) :
    H V t (V.smul u s v) =
      ∑ d ∈ range (t+1), ∑ a ∈ range (d+1),
        cbinom (2*p-s-2-a) (d-a) •
          V.smul (H V a u) (s+((d-a:ℕ):ℤ)) (H V (t-d) v) := by
  rw [H,LinearMap.smul_apply,L1pow_smul_comul V hu,smul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [smul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [H,LinearMap.smul_apply,V.smul_smul_left,V.smul_smul_right,smul_smul,← mul_assoc]
  rw [mul_assoc _ _ (K p s d a),coeff p s (Nat.le_of_lt_succ (mem_range.mp hd)) (Nat.le_of_lt_succ (mem_range.mp ha))]

omit [Module ℂ M] in
theorem triangle (D : ℕ) (F : ℕ → ℕ → M) (z : ∀ a b, D ≤ a+b → F a b = 0) :
    (∑ t ∈ range D, ∑ a ∈ range (t+1), F a (t-a)) =
      ∑ a ∈ range D, ∑ b ∈ range D, F a b := by
  rw [sum_range_sq_eq_sum_antidiagonal D F z]
  exact sum_congr rfl fun t _ => (Finset.Nat.sum_antidiagonal_eq_sum_range_succ F t).symm

#print axioms collision
end MonsterRoute.Opposite
end
