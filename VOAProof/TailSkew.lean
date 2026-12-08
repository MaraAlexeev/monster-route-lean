import ExponentialTail
import PrimitiveMatch

/-! Multiplication by exp(-z) cancels the translation in skew
symmetry for a functional sending translation to the identity. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 1400000
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {f : Dual ℂ A} (h : Parity.Test g f)

include h in
theorem translated (u x : A) (m : ℤ) :
    f (V.smul u m x) = E 1 (fun j => sgn (-(m+j)-1) * f (V.smul x (m+j) u)) := by
  obtain ⟨N,t⟩ := V.toPreVertexAlgebra.smul_eventually_zero x u
  rw [V.skew_mode,map_finsum f (skew_support_finite V u x (-m-1))]
  let k := (N-m+1).toNat
  rw [cut 1 k (fun i l => by rw [t _ (by unfold k at l;omega),map_zero,mul_zero])]
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.range k) ?_).trans ?_
  · intro j hj
    rw [Function.mem_support] at hj
    by_contra bad
    change j ∉ Finset.range k at bad
    rw [Finset.mem_range] at bad
    rw [map_smul,map_smul,h.powers,Y_apply_eq_smul,t _ (by unfold k at bad;omega),
      map_zero,smul_zero,smul_zero] at hj
    exact hj rfl
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,h.powers,Y_apply_eq_smul,show -m-1-j = -(m+j)-1 by ring,
    show -(-(m+j)-1)-1 = m+j by ring]
  simp only [smul_eq_mul,coeff,one_pow,one_div]

include h in
theorem cancel (u x : A) (hx : g x = x) (m : ℤ) (l : m ≤ -2) :
    E (-1) (fun i => f (V.smul u (m+i) x)) = 0 := by
  let F := fun j : ℕ => sgn (-(m+j)-1) * f (V.smul x (m+j) u)
  have endF : Ends F := by
    obtain ⟨N,t⟩ := V.toPreVertexAlgebra.smul_eventually_zero x u
    exact ⟨(N-m+1).toNat,fun j p => by simp [F,t (m+j) (by omega)]⟩
  have e (i : ℕ) : f (V.smul u (m+i) x) = E 1 (fun j => F (i+j)) := by
    rw [translated h]
    simp only [F,Nat.cast_add,add_assoc]
  simp_rw [e]
  rw [compose _ _ _ endF,neg_add_cancel,zero _ endF]
  simp only [F,Nat.cast_zero,add_zero,h.kill x hx u m l,mul_zero]

theorem avg_input {n : ℕ} {a : ℂ} (nz : a ≠ 0) {u} (hu : u ∈ part g a) (k x) :
    avg g n a (V.smul u k x) = V.smul u k (avg g n 1 x) := by
  rw [avg_val,avg_val,V.smul_smul_right]
  congr 1
  rw [PreVertexAlgebra.smul_def _ u k (∑ i ∈ Finset.range n, ((1:ℂ)^i)⁻¹ • (g^i) x),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← PreVertexAlgebra.smul_def,Aut.map_smul,power hu,V.smul_smul_left,inv_smul_smul₀ (pow_ne_zero _ nz),
    one_pow,inv_one,one_smul]

#print axioms cancel
end MonsterRoute.CyclicFinite
