import FrameShape

/-! A full cycle of length d contributes (d − 1/d)/24 to the
twisted ground weight. Linearity extends this calculation to signed
cycle decompositions. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

theorem cycle_sum (pn : 0 < N) {d : ℕ} (div : d ∣ N)
    (f : ℕ → ℂ) :
    cycleSum N d f = ∑ j ∈ Finset.range d, f (N/d*j) := by
  have pd := Nat.pos_of_dvd_of_pos div pn
  have pos := Nat.div_pos (Nat.le_of_dvd pn div) pd
  have eq := Nat.div_mul_cancel div
  have p := IsPrimitiveRoot.pow pn (primitive pn) eq.symm
  let _ : NeZero d := ⟨pd.ne'⟩
  have lt (a : ℕ) (ha : a < d) : N/d*a < N :=
    (Nat.mul_lt_mul_of_pos_left ha pos).trans_eq eq
  symm
  unfold cycleSum
  apply Finset.sum_bij (fun a _ => N/d*a)
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt a (Finset.mem_range.mp ha)),?_⟩
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_mul,← pow_mul,Nat.mul_comm a d,pow_mul,p.pow_eq_one,one_pow]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  · intro j hj
    obtain ⟨b,c⟩ := Finset.mem_filter.mp hj
    obtain ⟨a,ha,v⟩ := p.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp c)
    rw [← pow_mul] at v
    exact ⟨a,Finset.mem_range.mpr ha,(primitive pn).pow_inj (lt a ha) (Finset.mem_range.mp b) v⟩
  · exact fun _ _ => rfl

theorem quadratic_sum (p : ℂ) (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, (j:ℂ)*(p-j) =
      (n:ℂ)*(n-1)*(3*p-2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

def cost (N j : ℕ) : ℂ := (j:ℂ)*(N-j)

theorem cycle_cost (pn : 0 < N) {d : ℕ} (div : d ∣ N) :
    6 * cycleSum N d (cost N) = (N:ℂ)^2 * ((d:ℂ) - 1/d) := by
  let m := N/d
  have eq : (m:ℂ)*d = N := by exact_mod_cast Nat.div_mul_cancel div
  have nz : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos div pn).ne'
  have a (j : ℕ) : cost N (N/d*j) = (m:ℂ)^2 * ((j:ℂ)*(d-j)) := by
    unfold cost
    rw [Nat.cast_mul,← eq]
    change (m:ℂ)*j*(m*d-(m*j)) = _
    ring
  rw [cycle_sum pn div]
  simp_rw [a]
  rw [← Finset.mul_sum,mul_left_comm,quadratic_sum,← eq]
  field_simp
  ring

theorem shape_data (pn : 0 < N) {r : Axis → ℕ} (nonzero : ∀ i, 0 < r i)
    {c : ℕ → ℤ} (rep : Represents N (fun f => ∑ i, f (r i)) c) {a : ℕ} (b : Balance N a r) :
    (∑ d ∈ N.divisors, c d) = 0 ∧
    (∑ d ∈ N.divisors, c d * (d:ℤ)) = 24 ∧
    -(∑ d ∈ N.divisors, (c d:ℂ)/d) = 24 * ((a:ℂ)/N - 1) := by
  have pos (d) (hd : d ∈ N.divisors) := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 pn
  have fix := rep (fun j => if j = 0 then 1 else 0)
  have f (d) (hd : d ∈ N.divisors) :
      cycleSum N d (fun j => if j = 0 then 1 else 0) = 1 := by
    have div := (Nat.mem_divisors.mp hd).1
    have p := Nat.div_pos (Nat.le_of_dvd pn div) (pos d hd)
    rw [cycle_sum pn div]
    simp [p.ne',pos d hd]
  have fix' : ∑ d ∈ N.divisors, (c d:ℂ) * cycleSum N d (fun j => if j = 0 then 1 else 0) =
      ∑ d ∈ N.divisors, (c d:ℂ) := Finset.sum_congr rfl fun d hd => by rw [f d hd,mul_one]
  rw [fix'] at fix
  have total := rep (fun _ => 1)
  have t (d) (hd : d ∈ N.divisors) : cycleSum N d (fun _ => 1) = (d:ℂ) := by
    rw [cycle_sum pn (Nat.mem_divisors.mp hd).1]; simp
  have dim : ∑ d ∈ N.divisors, (c d:ℂ)*d = 24 := by
    calc
      _ = ∑ d ∈ N.divisors, (c d:ℂ)*cycleSum N d (fun _ => 1) :=
        Finset.sum_congr rfl fun d hd => by rw [t d hd]
      _ = _ := by rw [← total]; simp [Axis]
  refine ⟨?_,by exact_mod_cast dim,?_⟩
  · have z (i) : r i ≠ 0 := (nonzero i).ne'
    simp only [z,↓reduceIte,Finset.sum_const_zero] at fix
    exact_mod_cast fix.symm
  have en : 4*(N:ℂ)*a = ∑ i, cost N (r i) := by
    unfold cost
    have t := congrArg (Int.cast : ℤ → ℂ) b
    push_cast at t
    exact t
  have eq : (N:ℂ)^2 * (24 - ∑ d ∈ N.divisors, (c d:ℂ)/d) = 6 * (4*N*a) := by
    have rc : (∑ i, cost N (r i)) = _ := rep (cost N)
    rw [en,rc,← dim,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    linear_combination -(c d:ℂ) * cycle_cost pn (Nat.mem_divisors.mp hd).1
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pn.ne'
  field_simp
  apply mul_left_cancel₀ nz
  linear_combination eq

#print axioms shape_data
end MonsterRoute.Canonical.Quartic
