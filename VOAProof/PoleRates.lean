import Mathlib.NumberTheory.ZetaValues
import VOA.Moonshine.MoonshineCNRationalTraces

/-! A pole growing too fast forces another violation with at least
twice the rate per unit of denominator. This avoids choosing a cusp
of maximal rate or an ordering of the powers of a symmetry. -/
noncomputable section
namespace MonsterRoute.Modular
set_option maxHeartbeats 1000000

/-- O n s r means that a function for an element of order n has
growth rate r at some reduced rational of denominator s. -/
def propagates (O : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n s r, O n s r → 0 < r → ∀ p : ℕ, p.Prime → p ∣ s →
    (∃ t, O n (p*s) t ∧ (p:ℝ)^2*r ≤ t) ∨
    ∃ m t, O m (s/p) t ∧ r ≤ t ∧ n ≤ p*m

theorem double_rate {O : ℕ → ℕ → ℝ → Prop}
    (first : ∀ n r, O n 1 r → (n:ℝ)*r ≤ 1) (step : propagates O)
    {n s : ℕ} {r : ℝ} (h : O n s r) (pos : 0 < s) (bad : (s:ℝ) < n*r) :
    ∃ m d t, O m d t ∧ 0 < d ∧ (d:ℝ) < m*t ∧ 2*(r/s) ≤ t/d := by
  have ne : s ≠ 1 := by
    rintro rfl
    exact (not_lt_of_ge (first n r h)) (by simpa using bad)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd ne
  have ps : (0:ℝ) < s := by exact_mod_cast pos
  have pr : 0 < r := pos_of_mul_pos_right (ps.trans bad) (by positivity)
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have p0 : (0:ℝ) < p := by linarith
  rcases step n s r h pr p hp pd with ⟨t,ht,le⟩|⟨m,t,ht,le,ord⟩
  · refine ⟨n,p*s,t,ht,mul_pos hp.pos pos,?_,?_⟩
    · push_cast
      have a := mul_lt_mul_of_pos_left bad p0
      have b : (p:ℝ)*r ≤ t :=
        (mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ (p:ℝ)^2 by nlinarith) pr.le).trans le
      nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]
    · push_cast
      rw [← mul_div_assoc,div_le_div_iff₀ ps (mul_pos p0 ps)]
      nlinarith [mul_le_mul_of_nonneg_right le ps.le,
        mul_le_mul_of_nonneg_right pp (show 0 ≤ (p:ℝ)*r*s by positivity)]
  have eq : (p:ℝ)*(↑(s/p):ℝ) = s := by exact_mod_cast Nat.mul_div_cancel' pd
  have d : 0 < s/p := Nat.div_pos (Nat.le_of_dvd pos pd) hp.pos
  refine ⟨m,s/p,t,ht,d,?_,?_⟩
  · have b : (n:ℝ) ≤ (p:ℝ)*m := by exact_mod_cast ord
    apply lt_of_mul_lt_mul_left _ p0.le
    rw [eq,← mul_assoc]
    exact bad.trans_le ((mul_le_mul_of_nonneg_right b pr.le).trans
      (mul_le_mul_of_nonneg_left le (by positivity)))
  · have q : (0:ℝ) < (s/p:ℕ) := by exact_mod_cast d
    rw [← mul_div_assoc,div_le_div_iff₀ ps q,← eq]
    nlinarith [mul_le_mul_of_nonneg_right pp (show 0 ≤ r*(s/p:ℕ) by positivity),
      mul_le_mul_of_nonneg_right le (show 0 ≤ (p:ℝ)*(s/p:ℕ) by positivity)]

theorem rate_bound {O : ℕ → ℕ → ℝ → Prop}
    (bounded : ∃ B : ℝ, ∀ n s r, O n s r → r ≤ B)
    (first : ∀ n r, O n 1 r → (n:ℝ)*r ≤ 1) (step : propagates O)
    {n s : ℕ} {r : ℝ} (h : O n s r) (pos : 0 < s) : (n:ℝ)*r ≤ s := by
  by_contra! bad
  obtain ⟨B,hB⟩ := bounded
  have ps : (0:ℝ) < s := by exact_mod_cast pos
  have pr : 0 < r := pos_of_mul_pos_right (ps.trans bad) (by positivity)
  have walk (k : ℕ) : ∃ m d t, O m d t ∧ 0 < d ∧ (d:ℝ) < m*t ∧ 2^k*(r/s) ≤ t/d := by
    induction k with
    | zero => exact ⟨n,s,r,h,pos,bad,by simp⟩
    | succ k ih =>
      obtain ⟨m,d,t,u,v,w,e⟩ := ih
      obtain ⟨a,b,c,f,g,j,l⟩ := double_rate first step u v w
      exact ⟨a,b,c,f,g,j,by rw [pow_succ',mul_assoc]; exact le_trans (by gcongr) l⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/(r/s)) (by norm_num : (1:ℝ) < 2)
  have q := (div_lt_iff₀ (div_pos pr ps)).mp hk
  obtain ⟨m,d,t,u,v,w,e⟩ := walk k
  have dp : (1:ℝ) ≤ d := by exact_mod_cast v
  have tp : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one dp |>.trans w) (by positivity)
  exact (not_lt_of_ge (hB m d t u)) (q.trans_le (e.trans (div_le_self tp.le dp)))

#print axioms rate_bound
end MonsterRoute.Modular
end

/-! Measure exponential growth uniformly at the cusp. Multiplying
by a decaying exponential keeps the leading complex coefficient,
so a nonzero leading term cannot equal a sum of slower terms. -/
noncomputable section
namespace MonsterRoute.Modular
open Filter Topology Finset UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open VOA.Moonshine.ConwayNorton
open scoped MatrixGroups Real Manifold
set_option maxHeartbeats 1500000
variable {M N : ℕ}

def damp (r : ℝ) (z : ℍ) := Complex.exp (2*π*Complex.I*r*(z:ℂ))

def Leading (f : ℍ → ℂ) (r : ℝ) (c : ℂ) :=
  Tendsto (fun z => damp r z * f z) atImInfty (𝓝 c)

theorem damp_add (r s : ℝ) (z : ℍ) : damp (r+s) z = damp r z * damp s z := by
  rw [damp,damp,damp,← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring

theorem damp_mul (n : ℕ) (r : ℝ) (z : ℍ) : damp (n*r) z = damp r z ^ n := by
  rw [damp,damp,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem damp_zero {r : ℝ} (p : 0 < r) : Tendsto (damp r) atImInfty (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t := qParam_tendsto_atImInfty (inv_pos.mpr p)
  have e : damp r = fun z : ℍ => Function.Periodic.qParam r⁻¹ z := by
    funext z
    rw [damp,Function.Periodic.qParam,Complex.ofReal_inv,div_inv_eq_mul]
    congr 1
    ring
  rw [e]
  exact tendsto_zero_iff_norm_tendsto_zero.mp t

variable {f : ℍ → ℂ} {r s : ℝ} {c : ℂ}

theorem Leading.slower (h : Leading f r c) (lt : r < s) : Leading f s 0 := by
  have a := (damp_zero (sub_pos.mpr lt)).mul h
  rw [zero_mul] at a
  exact a.congr' (Eventually.of_forall fun z => by
    rw [← mul_assoc,← damp_add,sub_add_cancel])

theorem Leading.power (h : Leading f r c) (n : ℕ) :
    Leading (fun z => f z ^ n) (n*r) (c^n) := by
  exact (Filter.Tendsto.pow h n).congr' (Eventually.of_forall fun z => by simp only [damp_mul,mul_pow])

theorem Leading.monic (h : Leading f r c) (p : 0 < r) (P : Polynomial ℂ) (mon : P.Monic) :
    Leading (fun z => P.eval (f z)) (P.natDegree*r) (c^P.natDegree) := by
  let n := P.natDegree
  have term (i : ℕ) (le : i ≤ n) :
      Leading (fun z => P.coeff i * f z ^ i) (n*r) (if i = n then c^n else 0) := by
    by_cases e : i = n
    · subst i
      rw [ite_eq_left rfl,show P.coeff n = 1 from mon,show (fun z => 1 * f z ^ n) = _ from
        (funext (fun z => one_mul (f z ^ n)))]
      exact h.power n
    have t := (h.power i).slower (show (i:ℝ)*r < n*r from
      mul_lt_mul_of_pos_right (by exact_mod_cast (lt_of_le_of_ne le e)) p)
    rw [ite_eq_right e]
    have a := Filter.Tendsto.const_mul (P.coeff i) t
    rw [mul_zero] at a
    exact a.congr' (Eventually.of_forall fun z => by rw [mul_left_comm])
  have t := tendsto_finsetSum (range (n+1)) (fun i hi =>
    (show Tendsto _ atImInfty _ from term i (Nat.le_of_lt_succ (mem_range.mp hi))))
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_self n))] at t
  exact t.congr' (Eventually.of_forall fun z => by
    simp only [← mul_sum,Polynomial.eval_eq_sum_range, n])

theorem dominant {p : ℕ} (pos : 0 < r) (h : Leading f r c) (ne : c ≠ 0)
    (P : Polynomial ℂ) (mon : P.Monic) (deg : P.natDegree = p)
    (u : ℍ → ℂ) (v : ℕ → ℍ → ℂ)
    (eq : ∀ z, P.eval (f z) = u z + ∑ j ∈ range p, v j z)
    (a : Leading u (p*r) 0) (b : ∀ j ∈ range p, Leading (v j) (p*r) 0) : False := by
  have t := h.monic pos P mon
  rw [deg] at t
  unfold Leading at a b t
  have e := a.add (tendsto_finsetSum _ b)
  simp only [eq,mul_add,mul_sum,sum_const_zero,add_zero] at t e
  exact pow_ne_zero p ne (tendsto_nhds_unique t e)

#print axioms dominant
end MonsterRoute.Modular
end
