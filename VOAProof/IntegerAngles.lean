import RootSums

/-! Replace the complex angle sums by ordinary integers, including
for negative powers. The factors of two clear all denominators. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine Fractional Products
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {N : ℕ}

def powerSum (ds : List ℕ) (k : ℕ) : ℤ := (ds.map fun d => ram d d k).sum

theorem block_sums (pn : 0 < N) {ξ : ℂ} (pr : IsPrimitiveRoot ξ N) (k : ℕ)
    (ds : List ℕ) (div : ∀ d ∈ ds, d ∣ N) :
    ((pieces N ds).map (fun j => (ξ^j)^k)).sum = (powerSum ds k : ℂ) := by
  induction ds with
  | nil => simp [pieces,powerSum]
  | cons d ds ih =>
    have h : pieces N (d::ds) = (block N d : Multiset ℕ) + pieces N ds := by simp [pieces]
    rw [h,Multiset.map_add,Multiset.sum_add,ih (fun a ha => div a (List.mem_cons_of_mem _ ha))]
    have t := ram_correct pn pr k d (div d List.mem_cons_self) le_rfl
    simp only [Multiset.map_coe,Multiset.sum_coe,t,powerSum,List.map_cons,List.sum_cons,Int.cast_add]

theorem sum_angles (pn : 0 < N) {ξ : ℂ} (pr : IsPrimitiveRoot ξ N) (k : ℕ)
    {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N) {r : Axis → ℕ} (eq : angles r = pieces N ds) :
    ∑ i, (ξ^r i)^k = (powerSum ds k : ℂ) := by
  have t := block_sums pn pr k ds div
  rw [← eq,angles,Multiset.map_map,Finset.sum_map_val] at t
  exact t

def doubled (ds : List ℕ) (k : ℕ) (z : ℤ) : ℕ → ℤ
  | 1 => z * (2 * powerSum ds k)
  | 2 => z^2 * (2 * powerSum ds (k*2) + 48)
  | 3 => z^3 * (2 * powerSum ds (k*3) + 6 * powerSum ds k)
  | 4 => z^4 * (2 * powerSum ds (k*4) + 8 * powerSum ds (k*2) + 144)
  | _ => 0

theorem doubled_eq (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    {r : Axis → ℕ} (eq : angles r = pieces N ds) (k : ℕ) (z : ℤ) :
    ∀ j, 1 ≤ j → j ≤ 4 →
      (doubled ds k z j : ℂ) = 2^j * angleTrace N r k z j := by
  let x (i) := (Fractional.root N ^ r i)^k
  have nz (i) : x i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ((primitive pn).ne_zero pn.ne'))
  have a (j : ℕ) : ∑ i, x i ^ j = (powerSum ds (k*j) : ℂ) := by
    simp only [x,← pow_mul (Fractional.root N ^ _)]
    exact sum_angles pn (primitive pn) _ div eq
  have b (j : ℕ) : ∑ i, (x i)⁻¹ ^ j = (powerSum ds (k*j) : ℂ) := by
    have t := sum_angles pn (primitive pn).inv (k*j) div eq
    simp only [x,inv_pow,← pow_mul (Fractional.root N ^ _)] at *
    exact t
  have a1 : ∑ i, x i = (powerSum ds k : ℂ) := by simpa using a 1
  have b1 : ∑ i, (x i)⁻¹ = (powerSum ds k : ℂ) := by simpa using b 1
  have count : (Finset.univ : Finset Axis).card = 24 := by simp [Axis]
  intro j lo hi
  change _ = 2^j * ∑ i, ((z:ℂ)/2 * (x i + (x i)⁻¹))^j
  interval_cases j
  · have e (i) : 2^1 * ((z:ℂ)/2 * (x i + (x i)⁻¹))^1 = (z:ℂ)^1 * (x i + (x i)⁻¹) := by
      field_simp [nz i]
    rw [Finset.mul_sum]
    simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,a1,b1,doubled]
    push_cast
    ring
  · have e (i) : 2^2 * ((z:ℂ)/2 * (x i + (x i)⁻¹))^2 = (z:ℂ)^2 * (x i ^ 2 + (x i)⁻¹ ^ 2 + 2) := by
      field_simp [nz i]
      ring
    rw [Finset.mul_sum]
    simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,a,b,Finset.sum_const,count,nsmul_eq_mul,doubled]
    push_cast
    ring
  · have e (i) : 2^3 * ((z:ℂ)/2 * (x i + (x i)⁻¹))^3 = (z:ℂ)^3 * (x i ^ 3 + (x i)⁻¹ ^ 3 + 3 * (x i + (x i)⁻¹)) := by
      field_simp [nz i]
      ring
    rw [Finset.mul_sum]
    simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,a,b,a1,b1,doubled]
    push_cast
    ring
  · have e (i) : 2^4 * ((z:ℂ)/2 * (x i + (x i)⁻¹))^4 = (z:ℂ)^4 * (x i ^ 4 + (x i)⁻¹ ^ 4 + 4 * (x i ^ 2 + (x i)⁻¹ ^ 2) + 6) := by
      field_simp [nz i]
      ring
    rw [Finset.mul_sum]
    simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,a,b,Finset.sum_const,count,nsmul_eq_mul,doubled]
    push_cast
    ring

def score (ds : List ℕ) (k : ℕ) (z : ℤ) : ℤ :=
  let t := numerator (doubled ds k z)
  48*t 4 - 5040*t 3 + 141120*t 2 - 1048320*t 1

theorem score_nonneg (pn : 0 < N) {ds : List ℕ} (div : ∀ d ∈ ds, d ∣ N)
    {r : Axis → ℕ} (eq : angles r = pieces N ds) (ok : passes N r) (k : ℕ)
    (z : ℤ) (hz : z*z=1) : 0 ≤ score ds k z := by
  obtain ⟨m,hm,t⟩ := ok k z hz
  have e := doubled_eq pn div eq k z
  have h : (score ds k z : ℂ) = 16 * (m:ℂ) := by
    rw [← t]
    simp only [score,numerator]
    push_cast
    rw [e 4 (by decide) (by decide),e 3 (by decide) (by decide),
      e 2 (by decide) (by decide),e 1 (by decide) (by decide)]
    ring
  have p : score ds k z = 16*m := by exact_mod_cast h
  omega

#print axioms score_nonneg
end MonsterRoute.Canonical.Quartic
