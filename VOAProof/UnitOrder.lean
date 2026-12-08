import PrimeMarks
import DeltaOrder
import SignGap

noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem piece_div {p a : ℕ} (pa : 0 < a) (b : Bool) :
    high p a b ∣ p^a ∧ low p a b ∣ p^a := by
  cases b
  · exact ⟨one_dvd _,dvd_pow_self _ pa.ne'⟩
  exact ⟨dvd_refl _,pow_dvd_pow _ (by omega)⟩

theorem build_product (P : Finset ℕ) (a : ℕ → ℕ) (b : ℕ → Bool)
    (pr : ∀ p ∈ P, Nat.Prime p ∧ 0 < a p)
    (d : ℕ) (pd : 0 < d) (free : ∀ p ∈ P, ¬ p ∣ d) (div : d * (∏ p ∈ P, p^a p) ∣ N) :
    Realized N (12 * ∏ p ∈ P, ((p:ℤ)-1))
      (fun s => sizeAt d s * ∏ p ∈ P, localSize p (a p) (b p) s)
      (-24 * (if d = 1 then (1:ℂ) else 0) * ∏ p ∈ P, localFirst p (a p) (b p)) := by
  induction P using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty,mul_one] at div ⊢
    by_cases e : d = 1 <;> simpa [sizeAt,e] using scaled_delta d pd div
  | @insert p P n ih =>
    obtain ⟨hp,pa⟩ := pr p (mem_insert_self _ _)
    have nd := free p (mem_insert_self _ _)
    have c := (hp.coprime_iff_not_dvd.mpr nd).symm
    have cp (m : ℕ) (t : m ∣ p^a p) : d.Coprime m :=
      (c.pow_right _).of_dvd_right t
    have part (m : ℕ) (t : m ∣ p^a p) :
        Realized N (12 * ∏ q ∈ P, ((q:ℤ)-1))
          (fun s => sizeAt (d*m) s * ∏ q ∈ P, localSize q (a q) (b q) s)
          (-24 * (if d*m = 1 then (1:ℂ) else 0) * ∏ q ∈ P, localFirst q (a q) (b q)) := by
      have pm := Nat.pos_of_dvd_of_pos t (pow_pos hp.pos _)
      apply ih (fun q h => pr q (mem_insert_of_mem h)) _ (mul_pos pd pm)
      · intro q h v
        have hq := (pr q (mem_insert_of_mem h)).1
        rcases hq.dvd_mul.mp v with v|v
        · exact free q (mem_insert_of_mem h) v
        exact n (((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (v.trans t))) ▸ h)
      rw [prod_insert n,← mul_assoc] at div
      exact dvd_trans (mul_dvd_mul_right (mul_dvd_mul_left d t) _) div
    obtain ⟨v,w⟩ := piece_div (p := p) pa (b p)
    apply (((part _ v).scale p).sub (part _ w)).change
    · rw [prod_insert n]; ring
    · intro s
      rw [prod_insert n,size_mul (cp _ v),size_mul (cp _ w),← local_size hp pa]
      ring
    rw [prod_insert n,← local_first hp pa]
    have e (m : ℕ) : (if d*m = 1 then (1:ℂ) else 0) =
        (if d = 1 then (1:ℂ) else 0)*(if m = 1 then (1:ℂ) else 0) := by
      by_cases h : d = 1 <;> simp [h]
    rw [e,e]
    ring

#print axioms build_product
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1200000
variable {N : ℕ}

def coordinate (p : ↥N.primeFactors) : Marks N →* ℝ where
  toFun x := ((x p:ℤ):ℝ)
  map_one' := by simp
  map_mul' := by intros; simp

def bias (p : ↥N.primeFactors) : ℝ :=
  if N.factorization p.val = 1 then -(p.val:ℝ)⁻¹ else 0

def firstAt (x : Marks N) : ℂ :=
  -24 * ∏ p ∈ N.primeFactors, localFirst p (N.factorization p) (bit x p)

theorem first_formula (x : Marks N) : firstAt x =
    -24 * ((∏ p : ↥N.primeFactors, (p.val:ℝ)) * kernelValue coordinate bias x : ℝ) := by
  unfold firstAt kernelValue
  congr 1
  rw [← prod_attach]
  change (∏ p : ↥N.primeFactors, localFirst p.val (N.factorization p.val) (bit x p.val)) = _
  rw [← prod_mul_distrib,Complex.ofReal_prod]
  apply prod_congr rfl
  intro p _
  have n : (p.val:ℂ) ≠ 0 := by exact_mod_cast (prime_data p.property).1.ne_zero
  rcases Int.units_eq_one_or (x p) with e|e
  · simp [localFirst,bit,p.property,e,coordinate]
    ring
  · by_cases a : N.factorization p.val = 1
    · simp [localFirst,bit,p.property,e,coordinate,bias,a]
      field_simp
      ring
    · simp [localFirst,bit,p.property,e,coordinate,bias,a]

theorem marked_gap (E : Subgroup (Marks N)) [Fintype E] (outside : allPrimes N ∉ E) :
    (∑ x : E, (firstAt x.val - firstAt (allPrimes N * x.val))) ≠ 0 := by
  have sign (p : ↥N.primeFactors) (x : Marks N) :
      coordinate p x = 1 ∨ coordinate p x = -1 := by
    rcases Int.units_eq_one_or (x p) with e|e <;> simp [coordinate,e]
  have sep (x : Marks N) (h : ∀ p, coordinate p x = 1) : x = 1 := by
    funext p
    rcases Int.units_eq_one_or (x p) with e|e
    · exact e
    · have t := h p
      norm_num [coordinate,e] at t
  have small (p : ↥N.primeFactors) : -1 < bias p ∧ bias p < 1 := by
    have q : (1:ℝ) < p.val := by exact_mod_cast (prime_data p.property).1.one_lt
    unfold bias
    split
    · have a := inv_lt_one_of_one_lt₀ q
      have b := inv_pos.mpr (zero_lt_one.trans q)
      constructor <;> linarith
    norm_num
  have t := sign_gap coordinate E sign sep _ outside bias small
  let P := ∏ p : ↥N.primeFactors, (p.val:ℝ)
  have pp : 0 < P := prod_pos fun p _ => by exact_mod_cast (prime_data p.property).1.pos
  have n : ((P*difference E (allPrimes N) (kernelValue coordinate bias) : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos pp t).ne'
  convert mul_ne_zero (by norm_num : (-24:ℂ) ≠ 0) n using 1
  simp only [first_formula,difference,P,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sub,
    mul_sum,mul_sub]

#print axioms marked_gap
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1600000
variable {N : ℕ}

def commonWeight (N : ℕ) : ℤ := 12 * ∏ p ∈ N.primeFactors, ((p:ℤ)-1)

theorem single_mark (pn : 0 < N) (x : Marks N) :
    Realized N (commonWeight N) (targetOrder x) (firstAt x) := by
  have d := build_product (N := N) N.primeFactors N.factorization (bit x)
    (fun _ h => prime_data h) 1 one_pos (fun _ h => (prime_data h).1.not_dvd_one)
    (by rw [one_mul,← Nat.prod_primeFactors_pow_factorization pn.ne'])
  apply d.change rfl _ (by simp [firstAt])
  intro s
  simpa [sizeAt] using marked_order pn x s

variable (E : Subgroup (Marks N)) [Fintype E]

def signedOrder (s : ℕ) : ℝ :=
  ∑ x : E, (targetOrder x.val s - targetOrder (allPrimes N*x.val) s)

theorem unit_exists (pn : 0 < N) (outside : allPrimes N ∉ E) :
    ∃ c : ℂ, c ≠ 0 ∧ Realized N 0 (signedOrder E) c := by
  refine ⟨_,marked_gap E outside,?_⟩
  have h := Realized.sum univ (fun _ : E => commonWeight N - commonWeight N)
    (fun x s => targetOrder x.val s - targetOrder (allPrimes N*x.val) s)
    (fun x => firstAt x.val - firstAt (allPrimes N*x.val))
    (fun x _ => (single_mark pn _).sub (single_mark pn _))
  simp only [sub_self,sum_const_zero] at h
  exact h

open Classical in
theorem signed_value (s : ℕ) :
    signedOrder E s =
      (if regular N s ∧ mark N s ∈ E then (massAt N:ℝ)/((N/N.gcd s:ℕ):ℝ) else 0) -
      (if regular N s ∧ allPrimes N*mark N s ∈ E then (massAt N:ℝ)/((N/N.gcd s:ℕ):ℝ) else 0) := by
  classical
  have sum (y : Marks N) (r : ℝ) :
      (∑ x : E, if y = x.val then r else 0) = if y ∈ E then r else 0 := by
    by_cases m : y ∈ E
    · rw [ite_eq_left m]
      let z : E := ⟨y,m⟩
      rw [sum_eq_single z]
      · simp [z]
      · intro x _ ne
        exact ite_eq_right (fun e => ne (Subtype.ext e.symm))
      · simp
    simp [m,show ∀ x : E, y ≠ x.val from fun x e => m (e.symm ▸ x.property)]
  have eq (x : Marks N) : mark N s = allPrimes N*x ↔ allPrimes N*mark N s = x := by
    constructor
    · intro h; rw [h,← mul_assoc,square_mark,one_mul]
    · intro h; rw [← h,← mul_assoc,square_mark,one_mul]
  by_cases t : regular N s
  · simp only [signedOrder,sum_sub_distrib,targetOrder,t,true_and,eq,sum]
  simp [signedOrder,targetOrder,t]

omit [Fintype E] in
theorem disjoint_marks (outside : allPrimes N ∉ E) (x : Marks N)
    (a : allPrimes N*x ∈ E) : x ∉ E := by
  intro m
  exact outside (by simpa only [mul_assoc,square_mark,mul_one] using E.mul_mem a m)

theorem infinity_order (outside : allPrimes N ∉ E) :
    signedOrder E 0 = -(massAt N:ℝ) := by
  classical
  have reg : regular N 0 := fun _ _ _ => dvd_zero _
  have pn : N ≠ 0 := by
    intro n
    have e : allPrimes N = 1 := by
      funext p
      have h := p.property
      simp [n] at h
    exact outside (e.symm ▸ E.one_mem)
  rw [signed_value]
  simp [reg,mark_one,outside,square_mark,Nat.div_self (Nat.pos_of_ne_zero pn)]

#print axioms unit_exists
#print axioms signed_value
end MonsterRoute.Modular
end
