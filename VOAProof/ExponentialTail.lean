import OddFunctional
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Finite exponential convolutions. Extend linearly to the space of
all sequences so finite sums commute automatically with evaluation.
Every numerical evaluation uses an explicit tail bound. -/
noncomputable section
namespace MonsterRoute.CyclicFinite
open Module
set_option maxHeartbeats 1250000

def coeff (a : ℂ) (k : ℕ) := a^k / (k.factorial : ℂ)

theorem coeff_add (a b : ℂ) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), coeff a i * coeff b (k-i)) = coeff (a+b) k := by
  unfold coeff
  rw [add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l : i ≤ k := by have := Finset.mem_range.mp hi; omega
  have t : (k.choose i : ℂ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial l
  have n (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [n]
  linear_combination -a^i * b^(k-i) * t

theorem exists_eval (a : ℂ) :
    ∃ E : Dual ℂ (ℕ → ℂ), ∀ k x, E (fun i => if i = k then x else 0) = coeff a k * x := by
  let j : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ → ℂ) := Finsupp.lcoeFun
  obtain ⟨q,h⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun x y e => Finsupp.ext (congrFun e)))
  let f : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ (fun i => coeff a i • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  refine ⟨f.comp q,fun k x => ?_⟩
  have e : (fun i => if i = k then x else (0:ℂ)) = j (Finsupp.single k x) := by
    funext i
    simp [j,Finsupp.single_apply,eq_comm]
  have v (y) : q (j y) = y := LinearMap.congr_fun h y
  rw [e,LinearMap.comp_apply,v]
  simp [f]

def E (a : ℂ) : Dual ℂ (ℕ → ℂ) := (exists_eval a).choose

theorem single (a : ℂ) (k : ℕ) (x : ℂ) :
    E a (fun i => if i = k then x else 0) = coeff a k * x :=
  (exists_eval a).choose_spec k x

theorem scale (a c : ℂ) (f : ℕ → ℂ) :
    E a (fun i => c * f i) = c * E a f := map_smul (E a) c f

theorem sum {ι : Type} (a : ℂ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    E a (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, E a (f j) := by
  rw [← map_sum]
  exact congrArg (E a) (funext fun i => (Finset.sum_apply i s f).symm)

theorem cut (a : ℂ) {f : ℕ → ℂ} (N : ℕ) (h : ∀ i, N ≤ i → f i = 0) :
    E a f = ∑ i ∈ Finset.range N, coeff a i * f i := by
  have e : f = fun j => ∑ i ∈ Finset.range N, if j = i then f i else 0 := by
    funext j
    simp only [Finset.sum_ite_eq,Finset.mem_range]
    split
    · rfl
    · exact h j (by omega)
  conv_lhs => rw [e]
  rw [sum a _ (fun i j => if j = i then f i else 0)]
  exact Finset.sum_congr rfl fun i _ => single _ _ _

def Ends (f : ℕ → ℂ) := ∃ N, ∀ i, N ≤ i → f i = 0

theorem zero (f : ℕ → ℂ) (h : Ends f) : E 0 f = f 0 := by
  obtain ⟨N,t⟩ := h
  rw [cut 0 (N+1) (fun i l => t i (by omega)),Finset.sum_range_succ']
  simp [coeff]

theorem compose (a b : ℂ) (f : ℕ → ℂ) (h : Ends f) :
    E a (fun i => E b (fun j => f (i+j))) = E (a+b) f := by
  obtain ⟨N,t⟩ := h
  rw [cut a N (fun i l => by
    have z : (fun j => f (i+j)) = (0 : ℕ → ℂ) := funext fun j => t _ (by omega)
    rw [z,map_zero]),cut _ N t]
  let F := fun i j => coeff a i * (coeff b j * f (i+j))
  refine Eq.trans ?_ ((Finset.sum_range_diag_flip N F).symm.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [cut b (N-i) (fun j l => t _ (by omega)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← coeff_add,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l := Finset.mem_range.mp hi
  simp only [F,show i+(k-i) = k by omega,mul_assoc]

theorem index (a : ℂ) (f : ℕ → ℂ) (h : Ends f) :
    E a (fun i => i * f i) = a * E a (fun i => f (i+1)) := by
  obtain ⟨N,t⟩ := h
  rw [cut a (N+1) (fun i l => by rw [t i (by omega),mul_zero]),
    cut a N (fun i l => t _ (by omega)),Finset.sum_range_succ',Nat.cast_zero,zero_mul,mul_zero,
    add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have n : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [coeff,coeff,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

#print axioms compose
#print axioms index
end MonsterRoute.CyclicFinite
