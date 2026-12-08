import IntertwinerSkew

/-! A pair of mutually exchanged ordinary intertwiners is integral.
Descending from truncation removes every translation term at a
nonintegral index. The two remaining factors are the monodromy. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA Complex
set_option maxHeartbeats 1400000

def turn (n : ℂ) := exp (-(Real.pi * I) * (n+1))

private theorem twice {n : ℂ} (h : turn n * turn n = 1) : ∃ k : ℤ, n = k := by
  unfold turn at h
  rw [← exp_add] at h
  obtain ⟨k,e⟩ := exp_eq_one_iff.mp h
  refine ⟨-k-1,mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  push_cast
  linear_combination -e

private theorem integer_turn (n : ℤ) (j : ℕ) :
    turn (((-1-n:ℤ):ℂ)+j) = negOnePow n * (-1:ℂ)^j := by
  unfold turn
  rw [show -(Real.pi*I)*((((-1-n:ℤ):ℂ)+j)+1) = (((n-j:ℤ):ℂ))*(Real.pi*I) by push_cast;ring,
    exp_int_mul,exp_pi_mul_I,zpow_sub₀ (by norm_num),zpow_natCast,div_eq_mul_inv,← inv_pow,inv_neg_one]
  have t : negOnePow n = (-1:ℂ)^n := by
    rcases Int.even_or_odd n with h|h
    · simp [negOnePow,h,h.neg_one_zpow]
    · simp [negOnePow,Int.not_even_iff_odd.mpr h,h.neg_one_zpow]
  rw [t]

variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B P : LWModule W}

def Exchanged (Y : IntertwiningModes A.carrier B.carrier P.carrier)
    (Z : IntertwiningModes B.carrier A.carrier P.carrier) : Prop :=
  ∀ (u : A.carrier) (v : B.carrier) (n : ℂ), Z n v u =
    ∑ᶠ j : ℕ, (turn (n+j)/(j.factorial:ℂ)) • (P.isMod.Lm1^j) (Y (n+j) u v)

def IntegralModes (Y : IntertwiningModes A.carrier B.carrier P.carrier) : Prop :=
  ∀ (n : ℂ), (¬∃ k : ℤ, n = k) → ∀ u v, Y n u v = 0

variable {Y : IntertwiningModes A.carrier B.carrier P.carrier}
    {Z : IntertwiningModes B.carrier A.carrier P.carrier}

theorem Exchanged.skew (h : Exchanged (A:=A) (B:=B) (P:=P) Y Z) :
    Skew (A:=A) (B:=B) (P:=P) Y Z := by
  intro u v n
  rw [h,smul_finsum]
  refine finsum_congr fun j => ?_
  rw [integer_turn,smul_smul,show (((-1-n:ℤ):ℂ)+j) = ((-1-(n-j):ℤ):ℂ) by push_cast;ring,
    mul_div_assoc]

private theorem first_only (h : Exchanged (A:=A) (B:=B) (P:=P) Y Z)
    (u : A.carrier) (v : B.carrier) (n : ℂ) (e : ∀ j : ℕ, 0 < j → Y (n+j) u v = 0) :
    Z n v u = turn n • Y n u v := by
  rw [h,finsum_eq_single _ (0:ℕ) (fun j ne => by rw [e j (Nat.pos_of_ne_zero ne),map_zero,smul_zero])]
  simp

theorem integral (a : IsIntertwiningOperator A.isMod B.isMod P.isMod Y)
    (b : IsIntertwiningOperator B.isMod A.isMod P.isMod Z)
    (h : Exchanged (A:=A) (B:=B) (P:=P) Y Z) (g : Exchanged (A:=B) (B:=A) (P:=P) Z Y) :
    IntegralModes (A:=A) (B:=B) (P:=P) Y := by
  intro n ne u v
  obtain ⟨c,r⟩ := a.truncation u v n
  obtain ⟨d,s⟩ := b.truncation v u n
  have t (m : ℕ) (k : ℤ) (l : max c d - k ≤ (m:ℤ)) :
      Y (n+k) u v = 0 ∧ Z (n+k) v u = 0 := by
    induction m generalizing k with
    | zero => exact ⟨r k (by omega),s k (by omega)⟩
    | succ m ih =>
      have big (j : ℕ) (p : 0 < j) : Y (n+k+j) u v = 0 ∧ Z (n+k+j) v u = 0 := by
        rw [show n+k+j = n+((k+j:ℤ):ℂ) by push_cast;ring]
        exact ih _ (by omega)
      have x := first_only h u v (n+k) (fun j p => (big j p).1)
      have y := first_only g v u (n+k) (fun j p => (big j p).2)
      rw [x,smul_smul] at y
      have nz : turn (n+k)*turn (n+k)-1 ≠ 0 := by
        intro q
        obtain ⟨i,e⟩ := twice (sub_eq_zero.mp q)
        exact ne ⟨i-k,by push_cast;linear_combination e⟩
      have z : Y (n+k) u v = 0 := (smul_eq_zero.mp (show
        (turn (n+k)*turn (n+k)-1) • Y (n+k) u v = 0 by rw [sub_smul,← y,one_smul,sub_self])).resolve_left nz
      exact ⟨z,by rw [x,z,smul_zero]⟩
  simpa using (t (max c d).toNat 0 (by omega)).1

#print axioms integral
end MonsterRoute.Channels
