import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Factorization.Basic

/-! Two adjacent dilations isolate one end of the possible prime
exponents in a cusp denominator. The same subtraction computes
the first correction to the normalized product at infinity. -/
noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1200000

def sizeAt (d s : ℕ) : ℝ := (d.gcd s:ℝ)^2/d

theorem size_mul {d e : ℕ} (c : d.Coprime e) (s : ℕ) :
    sizeAt (d*e) s = sizeAt d s * sizeAt e s := by
  have h := c.gcd_mul s
  rw [Nat.gcd_comm s,Nat.gcd_comm s d,Nat.gcd_comm s e] at h
  simp only [sizeAt,h,Nat.cast_mul,mul_pow,mul_div_mul_comm]

def high (p a : ℕ) (b : Bool) := if b then p^a else 1
def low (p a : ℕ) (b : Bool) := if b then p^(a-1) else p
def localMass (p a : ℕ) := p^(a-1)*(p^2-1)
def selected (p a : ℕ) (b : Bool) (s : ℕ) : Prop :=
  if b then p^a ∣ s else ¬ p ∣ s

open Classical in
def localSize (p a : ℕ) (b : Bool) (s : ℕ) : ℝ :=
  if selected p a b s then (localMass p a:ℝ) / (if b then 1 else (p:ℝ)^a) else 0

def localFirst (p a : ℕ) (b : Bool) : ℂ :=
  if b then (if a = 1 then -1 else 0) else p

theorem gcd_drop {p a s : ℕ} (hp : p.Prime) (n : ¬ p^(a+1) ∣ s) :
    (p^(a+1)).gcd s = (p^a).gcd s := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    obtain ⟨j,t,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^(a+1)) s)
    have ne : j ≠ a+1 := by
      rintro rfl
      exact n (e ▸ Nat.gcd_dvd_right _ _)
    rw [e]
    exact pow_dvd_pow p (by omega)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (pow_dvd_pow p (by omega))) (Nat.gcd_dvd_right _ _)

theorem local_size {p a : ℕ} (hp : p.Prime) (pa : 0 < a) (b : Bool) (s : ℕ) :
    (p:ℝ)*sizeAt (high p a b) s - sizeAt (low p a b) s = localSize p a b s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
  have n : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have le : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  have mass : (localMass p (a+1):ℝ) = (p:ℝ)^a*(p^2-1) := by
    simp [localMass,Nat.cast_sub le]
  cases b
  · by_cases d : p ∣ s
    · simp [high,low,sizeAt,localSize,selected,d,Nat.gcd_eq_left d]
      field_simp
      ring
    · simp [high,low,sizeAt,localSize,selected,d,(hp.coprime_iff_not_dvd.mpr d).gcd_eq_one,mass,
        pow_succ]
      field_simp
  · by_cases d : p^(a+1) ∣ s
    · have t := (pow_dvd_pow p (show a ≤ a+1 by omega)).trans d
      simp [high,low,sizeAt,localSize,selected,d,Nat.gcd_eq_left d,Nat.gcd_eq_left t,mass]
      field_simp
      ring
    · simp [high,low,sizeAt,localSize,selected,d,gcd_drop hp d]
      field_simp
      ring

theorem local_first {p a : ℕ} (hp : p.Prime) (pa : 0 < a) (b : Bool) :
    (p:ℂ)*(if high p a b = 1 then (1:ℂ) else 0) -
      (if low p a b = 1 then (1:ℂ) else 0) = localFirst p a b := by
  cases b
  · simp [high,low,localFirst,hp.ne_one]
  by_cases e : a = 1
  · subst a; simp [high,low,localFirst,hp.ne_one]
  simp [high,low,localFirst,e,hp.ne_one,pa.ne',show a-1 ≠ 0 by omega]

#print axioms local_size
end MonsterRoute.Modular
end

/-! A sign records whether a prime of the level divides the cusp
denominator. At an exact divisor this single bit determines the full
prime power. -/
noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1200000

abbrev Marks (N : ℕ) := (p : ↥N.primeFactors) → ℤˣ

def mark (N s : ℕ) : Marks N := fun p => if p.val ∣ s then -1 else 1
def allPrimes (N : ℕ) : Marks N := fun _ => -1

variable {N s : ℕ}

def bit (x : Marks N) (p : ℕ) : Bool :=
  if h : p ∈ N.primeFactors then decide (x ⟨p,h⟩ = -1) else false

def regular (N s : ℕ) : Prop := ∀ p ∈ N.primeFactors, p ∣ s → p^N.factorization p ∣ s

theorem prime_data {p : ℕ} (h : p ∈ N.primeFactors) : Nat.Prime p ∧ 0 < N.factorization p :=
  ⟨(Nat.mem_primeFactors.mp h).1,by
    have t : p ∈ N.factorization.support := by simpa using h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp t)⟩

theorem mark_gcd (N s : ℕ) : mark N (N.gcd s) = mark N s := by
  funext p
  have n := (Nat.mem_primeFactors.mp p.property).2.1
  have e : p.val ∣ N.gcd s ↔ p.val ∣ s :=
    ⟨fun h => h.trans (Nat.gcd_dvd_right _ _),Nat.dvd_gcd n⟩
  simp [mark,e]

theorem mark_complement {d w : ℕ} (ord : N = d*w) (cop : Nat.Coprime d w) :
    mark N d = allPrimes N * mark N w := by
  funext p
  obtain ⟨hp,n,_⟩ := Nat.mem_primeFactors.mp p.property
  have n : p.val ∣ d*w := dvd_trans n (dvd_of_eq ord)
  by_cases a : p.val ∣ d
  · have b : ¬ p.val ∣ w := fun h => hp.not_dvd_one
      (cop.gcd_eq_one ▸ Nat.dvd_gcd a h)
    simp [mark,allPrimes,a,b]
  · have b := (hp.dvd_mul.mp n).resolve_left a
    simp [mark,allPrimes,a,b]

theorem regular_of_exact (cop : Nat.Coprime (N.gcd s) (N / N.gcd s)) : regular N s := by
  intro p h d
  obtain ⟨hp,n,_⟩ := Nat.mem_primeFactors.mp h
  have no : ¬ p ∣ N / N.gcd s := fun t => hp.not_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd n d) t)
  have dv : p^N.factorization p ∣ N.gcd s * (N / N.gcd s) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact Nat.ordProj_dvd N p
  exact ((hp.coprime_pow_of_not_dvd no).symm.dvd_of_dvd_mul_right dv).trans (Nat.gcd_dvd_right _ _)

theorem gcd_product (P : Finset ℕ) (h : P ⊆ N.primeFactors) (s : ℕ) :
    (∏ p ∈ P, p^N.factorization p).gcd s = ∏ p ∈ P, (p^N.factorization p).gcd s := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P n ih =>
    have hp := (prime_data (h (mem_insert_self p P))).1
    have sub : P ⊆ N.primeFactors := fun _ m => h (mem_insert_of_mem m)
    have no : ¬ p ∣ ∏ q ∈ P, q^N.factorization q := by
      intro e
      obtain ⟨q,m,t⟩ := (hp.prime.dvd_finsetProd_iff (S := P) (fun q => q^N.factorization q)).mp e
      exact n (((Nat.prime_dvd_prime_iff_eq hp (prime_data (sub m)).1).mp
        (hp.dvd_of_dvd_pow t)) ▸ m)
    rw [prod_insert n,prod_insert n,Nat.gcd_comm,(hp.coprime_pow_of_not_dvd no).symm.gcd_mul,
      Nat.gcd_comm s,Nat.gcd_comm s,ih sub]

theorem marked_gcd (pn : 0 < N) (reg : regular N s) :
    N.gcd s = ∏ p ∈ N.primeFactors, if p ∣ s then p^N.factorization p else 1 := by
  have q := gcd_product N.primeFactors (Subset.refl _) s
  rw [← Nat.prod_primeFactors_pow_factorization pn.ne'] at q
  rw [q]
  apply prod_congr rfl
  intro p h
  by_cases d : p ∣ s
  · rw [ite_eq_left d,Nat.gcd_eq_left (reg p h d)]
  rw [ite_eq_right d]
  exact ((prime_data h).1.coprime_pow_of_not_dvd d).symm.gcd_eq_one

theorem same_denominator {t : ℕ} (pn : 0 < N) (a : regular N s) (b : regular N t)
    (e : mark N s = mark N t) : N.gcd s = N.gcd t := by
  rw [marked_gcd pn a,marked_gcd pn b]
  apply prod_congr rfl
  intro p h
  have q := congrFun e ⟨p,h⟩
  by_cases v : p ∣ s <;> by_cases w : p ∣ t <;> simp [mark,v,w] at q ⊢

#print axioms same_denominator
end MonsterRoute.Modular
end

noncomputable section
namespace MonsterRoute.Modular
open Finset
set_option maxHeartbeats 1200000
variable {N s : ℕ}

def massAt (N : ℕ) := ∏ p ∈ N.primeFactors, localMass p (N.factorization p)

theorem mass_pos (N : ℕ) : 0 < massAt N := by
  apply prod_pos
  intro p h
  have hp := (prime_data h).1
  exact mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)))

theorem mark_one (N : ℕ) : mark N 0 = allPrimes N := by
  funext p; simp [mark,allPrimes]

theorem square_mark (x : Marks N) : x*x = 1 := by
  funext p
  rcases Int.units_eq_one_or (x p) with a|a <;> simp [a]

theorem selection (x : Marks N) :
    (∀ p ∈ N.primeFactors, selected p (N.factorization p) (bit x p) s) ↔
      regular N s ∧ mark N s = x := by
  constructor
  · intro all
    constructor
    · intro p h d
      have a := all p h
      unfold selected at a
      split at a
      · exact a
      · contradiction
    funext p
    have a := all p.val p.property
    have q := (prime_data p.property).2
    have e : p.val ∣ p.val ^ N.factorization p.val := dvd_pow_self _ q.ne'
    rcases Int.units_eq_one_or (x p) with h|h
    · simp [selected,bit,p.property,h] at a
      simp [mark,a,h]
    · simp [selected,bit,p.property,h] at a
      simp [mark,e.trans a,h]
  · rintro ⟨reg,rfl⟩ p h
    by_cases d : p ∣ s
    · simpa [selected,bit,h,mark,d] using reg p h d
    simp [selected,bit,h,mark,d]

theorem marked_width (pn : 0 < N) (reg : regular N s) :
    (∏ p ∈ N.primeFactors, if p ∣ s then 1 else p^N.factorization p) = N / N.gcd s := by
  apply Nat.eq_div_of_mul_eq_left (Nat.gcd_pos_of_pos_left s pn).ne'
  rw [marked_gcd pn reg,← prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization pn.ne').symm
  exact prod_congr rfl (fun p _ => by split <;> simp)

open Classical in
def targetOrder (x : Marks N) (s : ℕ) : ℝ :=
  if regular N s ∧ mark N s = x then (massAt N:ℝ) / ((N / N.gcd s:ℕ):ℝ) else 0

theorem marked_order (pn : 0 < N) (x : Marks N) (s : ℕ) :
    (∏ p ∈ N.primeFactors, localSize p (N.factorization p) (bit x p) s) = targetOrder x s := by
  classical
  unfold targetOrder
  split
  next h =>
    have t := (selection x).mpr h
    obtain ⟨reg,rfl⟩ := h
    rw [← marked_width pn reg,massAt,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
    apply prod_congr rfl
    intro p m
    rw [localSize,ite_eq_left (t p m)]
    by_cases d : p ∣ s <;> simp [bit,m,mark,d]
  next h =>
    have t := mt (selection x).mp h
    push Not at t
    obtain ⟨p,m,n⟩ := t
    exact prod_eq_zero m (by rw [localSize,ite_eq_right n])

#print axioms marked_order
end MonsterRoute.Modular
end
