import ChannelTerms
import VOA.Moonshine.LatticeTwistedScalar
import VOA.Moonshine.HeisenbergTwistedModuleFieldComm

/-! The two iterate channels are related by translation, even for
fractional total mode. This calculation uses no moving Jacobi. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.VertexOperatorAlgebra Module TwistedReduction
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def Reversed (T : ℂ) (d e : ℤ → ℂ) : Prop :=
  ∃ b : ℤ, (∀ n, n < b → d n = 0) ∧ (∀ n, n < b → e n = 0) ∧
    ∀ k : ℕ, e (b+k) = negOnePow (b+k) * ∑ j ∈ Finset.range (k+1),
      cbinom (T+b+1+k) j * d (b+((k-j:ℕ):ℤ))

variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (N : ℕ)

def Derivative : Prop := ∀ u (k : ℤ) x, Y (V.toPreVertexAlgebra.T u) k x =
    (-(k:ℂ)/N) • Y u (k-N) x

theorem repeated (pos : 0 < N) (deriv : Derivative V Y N) (u : A) (k : ℤ) (x : M)
    (j : ℕ) : (j.factorial:ℂ)⁻¹ • Y ((V.toPreVertexAlgebra.T^j) u) k x =
      ((-1:ℂ)^j * cbinom ((k:ℂ)/N) j) • Y u (k-j*N) x := by
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  induction j generalizing k with
  | zero => simp [cbinom]
  | succ j ih =>
    rw [pow_succ',End.mul_apply,deriv,Nat.factorial_succ,Nat.cast_mul,mul_inv,mul_smul,
      smul_comm (j.factorial:ℂ)⁻¹,ih,show k-N-j*N = k-(j.succ:ℤ)*N by push_cast;ring,
      show ((↑(k-N:ℤ):ℂ)/N) = (k:ℂ)/N-1 by push_cast;field_simp]
    simp only [smul_smul,Nat.cast_add,Nat.cast_one,pow_succ]
    congr 1
    have e := cbinom_succ_mul ((k:ℂ)/N) j
    have nz : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [(eq_div_iff nz).mpr e]
    ring

private theorem sign (n : ℤ) (j : ℕ) : sgn (n-j) * (-1:ℂ)^j = negOnePow n := by
  change negOnePow _ * _ = _
  rw [← negOnePow_natCast,← negOnePow_add,sub_add_cancel]

theorem reversed (pos : 0 < N) (deriv : Derivative V Y N) (u v : A) (x : M)
    (f : M →ₗ[ℂ] ℂ) (t : ℤ) :
    Reversed ((t:ℂ)/N) (iterated V Y N u v x f t) (iterated V Y N v u x f t) := by
  obtain ⟨a,h⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  obtain ⟨c,g⟩ := V.toPreVertexAlgebra.smul_eventually_zero v u
  let b := min (-a) (-c)
  refine ⟨b,fun n l => by simp [iterated,h (-1-n) (by unfold b at l;omega)],
    fun n l => by simp [iterated,g (-1-n) (by unfold b at l;omega)],?_⟩
  intro k
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [iterated,V.skew_mode,finsum_eq_sum_of_support_subset _ (s:=Finset.range (k+1))]
  · simp only [map_sum,Finset.sum_apply,LinearMap.sum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have z : -(-1-(b+(k:ℤ)))-1-(j:ℤ) = b+k-j := by ring
    have w : (V.Y u) (b+k-j) v = V.smul u (-1-(b+((k-j:ℕ):ℤ))) v := by
      change _ = (V.Y u) (-(-1-(b+((k-j:ℕ):ℤ)))-1) v
      rw [show -(-1-(b+((k-j:ℕ):ℤ)))-1 = b+k-j by
        rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hj : j ≤ k)]
        ring]
    simp only [z,w,map_smul,Pi.smul_apply,LinearMap.smul_apply]
    rw [smul_comm _ (sgn _),← map_smul f,repeated V Y N pos deriv]
    have s : ((↑(t+(b+k+1)*(N:ℤ)):ℂ)/N) = (t:ℂ)/N+b+1+k := by
      push_cast;field_simp;ring
    rw [s,show t+(b+k+1)*(N:ℤ)-j*N = t+(b+((k-j:ℕ):ℤ)+1)*N by
      rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hj : j ≤ k)];ring]
    simp only [iterated,map_smul,smul_eq_mul]
    linear_combination cbinom ((t:ℂ)/N+b+1+k) j *
      f (Y (V.smul u (-1-(b+((k-j:ℕ):ℤ))) v) (t+(b+((k-j:ℕ):ℤ)+1)*N) x) * sign (b+k) j
  · intro j hj
    by_contra no
    have z : (V.Y u) (-(-1-(b+(k:ℤ)))-1-(j:ℤ)) v = 0 := by
      have e := h (-1-(b+k-j)) (by simp at no;unfold b;omega)
      change (V.Y u) (-(-1-(b+k-j))-1) v = 0 at e
      rwa [show -(-1-(b+(k:ℤ)))-1-(j:ℤ) = -(-1-(b+k-j))-1 by ring]
    exact hj (by simp only [z,map_zero,smul_zero])

#print axioms reversed
end MonsterRoute.Channels
