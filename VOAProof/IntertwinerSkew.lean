import ChannelSkew
import OrdinaryEquation

/-! Skew symmetry of the first product gives the reflected iterate
relation through an arbitrary second intertwiner. The total mode
can be fractional. No ambient extension is required. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA VOA.TwistedReduction VOA.Huang.MatrixCoeff Module
set_option maxHeartbeats 1500000
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B X P Z : LWModule W}

def Skew (I : IntertwiningModes A.carrier B.carrier P.carrier)
    (J : IntertwiningModes B.carrier A.carrier P.carrier) : Prop :=
  ∀ (u : A.carrier) (v : B.carrier) (n : ℤ),
    J (((-1-n:ℤ):ℂ)) v u = negOnePow n • ∑ᶠ j : ℕ,
      (((-1:ℂ)^j)/(j.factorial:ℂ)) • (P.isMod.Lm1^j) (I (((-1-(n-j):ℤ):ℂ)) u v)

private theorem translate_mode {Y} (h : IsIntertwiningOperator P.isMod X.isMod Z.isMod Y)
    (w : P.carrier) (r : ℂ) (j : ℕ) :
    (((-1:ℂ)^j)/(j.factorial:ℂ)) • Y r ((P.isMod.Lm1^j) w) = cbinom r j • Y (r-j) w := by
  induction j generalizing r with
  | zero => simp [cbinom]
  | succ j ih =>
    have n : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have e := cbinom_succ_mul r j
    rw [pow_succ' P.isMod.Lm1,End.mul_apply,h.L_neg_one,← mul_smul,
      show ((-1:ℂ)^j.succ)/(j.succ.factorial:ℂ)*(-r) =
          (r/((j:ℂ)+1))*(((-1:ℂ)^j)/(j.factorial:ℂ)) by
        rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv];ring,
      mul_smul,ih,smul_smul,(eq_div_iff n).mpr e,Nat.cast_succ,show r-1-j = r-(j+1:ℂ) by ring]
    congr 1
    ring

def iterLine (I : IntertwiningModes A.carrier B.carrier P.carrier)
    (Y : IntertwiningModes P.carrier X.carrier Z.carrier)
    (u : A.carrier) (v : B.carrier) (x : X.carrier) (f : Z.carrier →ₗ[ℂ] ℂ)
    (T : ℂ) (n : ℤ) :=
  f (Y (T+n+1) (I (((-1-n:ℤ):ℂ)) u v) x)

theorem Skew.reversed {I J Y} (i : IsIntertwiningOperator A.isMod B.isMod P.isMod I)
    (j : IsIntertwiningOperator B.isMod A.isMod P.isMod J)
    (y : IsIntertwiningOperator P.isMod X.isMod Z.isMod Y)
    (s : Skew (A:=A) (B:=B) (P:=P) I J)
    (u : A.carrier) (v : B.carrier) (x : X.carrier) (f : Z.carrier →ₗ[ℂ] ℂ)
    (T : ℂ) :
    Reversed T (iterLine (A:=A) (B:=B) (P:=P) (X:=X) (Z:=Z) I Y u v x f T)
      (iterLine (A:=B) (B:=A) (P:=P) (X:=X) (Z:=Z) J Y v u x f T) := by
  obtain ⟨a,h⟩ := i.truncation u v 0
  obtain ⟨c,g⟩ := j.truncation v u 0
  simp only [zero_add] at h g
  let b := min (-a) (-c)
  refine ⟨b,fun n l => by simp only [iterLine,h (-1-n) (by unfold b at l;omega),map_zero,
    LinearMap.zero_apply],fun n l => by simp only [iterLine,g (-1-n) (by unfold b at l;omega),map_zero,
      LinearMap.zero_apply],?_⟩
  intro k
  rw [iterLine,s,finsum_eq_sum_of_support_subset _ (s:=Finset.range (k+1))]
  · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_sum,LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [iterLine,Nat.cast_sub l,show b+(k:ℤ)-m = b+(k-m:ℤ) by ring]
    push_cast
    rw [show T+((b:ℂ)+k)+1 = T+b+1+k by ring,show T+((b:ℂ)+(k-m:ℂ))+1 = T+b+1+k-m by ring]
    have t := congrArg (fun R : X.carrier →ₗ[ℂ] Z.carrier => f (R x))
      (translate_mode y (I (-1-((b:ℂ)+(k-m:ℂ))) u v) (T+b+1+k) m)
    simpa only [LinearMap.smul_apply,map_smul,smul_eq_mul] using t
  · intro m hm
    by_contra no
    exact hm (by simp only [h (-1-(b+k-m)) (by simp at no;unfold b;omega),map_zero,smul_zero])

#print axioms Skew.reversed
end MonsterRoute.Channels
