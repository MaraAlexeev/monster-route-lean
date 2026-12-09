import NaturalGrade
import Mathlib.Algebra.Field.GeomSum
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-! Fourier projections on an arbitrary object. They are natural even
on extensions. Each projection lands in the indicated monodromy
eigenspace. No splitting of an idempotent is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory Finset
namespace MonsterRoute.OppositeTensor.Grade
universe v u
variable {n : ℕ} [NeZero n] {ζ : ℂ}
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    {Z W : C}

def part (ζ : ℂ) (t : End Z) (j : Fin n) : End Z :=
  (n:ℂ)⁻¹ • ∑ k ∈ range n, ((ζ^j.val)⁻¹ ^ k) • t^k

private theorem roots (h : IsPrimitiveRoot ζ n) (k : ℕ) (lt : k < n) :
    (∑ j : Fin n, (ζ^j.val)⁻¹ ^ k) = if k = 0 then (n:ℂ) else 0 := by
  split
  · rename_i e
    simp [e]
  · rename_i ne
    have b : (ζ^k)⁻¹ ≠ 1 := by
      rw [Ne,inv_eq_one]
      exact fun e => ne (h.pow_inj lt (NeZero.pos n) (by simpa using e))
    have e (j : Fin n) : (ζ^j.val)⁻¹ ^ k = (ζ^k)⁻¹ ^ j.val := by
      rw [inv_pow,inv_pow,pow_right_comm]
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ζ^k)⁻¹ ^ j),geom_sum_eq b,
      inv_pow,pow_right_comm ζ k,h.pow_eq_one,one_pow,inv_one,sub_self,zero_div]

theorem total (h : IsPrimitiveRoot ζ n) (t : End Z) : ∑ j : Fin n, part ζ t j = 1 := by
  unfold part
  rw [← Finset.smul_sum,sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [sum_congr rfl (fun k hk => congrArg (fun c : ℂ => c • (t^k : End Z))
    (roots h k (mem_range.mp hk)))]
  simp only [ite_smul,zero_smul,sum_ite_eq',mem_range,NeZero.pos n,ite_true,pow_zero]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) _

theorem eigen (h : IsPrimitiveRoot ζ n) (t : End Z) (period : t^n = 1) (j : Fin n) :
    part ζ t j ≫ t = (ζ^j.val) • part ζ t j := by
  let a := ζ^j.val
  have nz : a ≠ 0 := pow_ne_zero _ (h.ne_zero (NeZero.ne n))
  have an : a^n = 1 := by rw [show a = ζ^j.val from rfl,pow_right_comm,h.pow_eq_one,one_pow]
  let b (k : ℕ) : End Z := (a⁻¹ ^ k) • t^k
  have eq : b n = b 0 := by simp [b,period,inv_pow,an]
  have shift : ∑ k ∈ range n, b (k+1) = ∑ k ∈ range n, b k := by
    have z := (sum_range_succ' b n).symm.trans (sum_range_succ b n)
    rw [eq] at z
    exact add_right_cancel z
  have step (k : ℕ) : b k ≫ t = a • b (k+1) := by
    unfold b
    rw [Linear.smul_comp,pow_succ',pow_succ',End.mul_def,smul_smul,← mul_assoc,
      mul_inv_cancel₀ nz,one_mul]
  change ((n:ℂ)⁻¹ • ∑ k ∈ range n, b k) ≫ t = a • ((n:ℂ)⁻¹ • ∑ k ∈ range n, b k)
  rw [Linear.smul_comp,Preadditive.sum_comp,smul_comm a]
  simp_rw [step]
  rw [← Finset.smul_sum,shift]

omit [NeZero n] in
theorem through {t : End Z} {u : End W} (f : Z ⟶ W) (hf : f ≫ u = t ≫ f)
    (ζ : ℂ) (j : Fin n) : f ≫ part ζ u j = part ζ t j ≫ f := by
  have e (k : ℕ) : f ≫ (u^k : End W) = (t^k : End Z) ≫ f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,End.mul_def,pow_succ,End.mul_def,← Category.assoc,hf,
        Category.assoc,ih,Category.assoc]
  unfold part
  rw [Linear.comp_smul,Linear.smul_comp,Preadditive.comp_sum,Preadditive.sum_comp]
  exact congrArg (fun v : Z ⟶ W => (n:ℂ)⁻¹ • v) (sum_congr rfl fun k _ => by
    rw [Linear.comp_smul,Linear.smul_comp,e])

theorem square (h : IsPrimitiveRoot ζ n) (t : End Z) (period : t^n = 1) (j : Fin n) :
    part ζ t j ≫ part ζ t j = part ζ t j := by
  let P := part ζ t j
  let a := ζ^j.val
  have nz : a ≠ 0 := pow_ne_zero _ (h.ne_zero (NeZero.ne n))
  have e (k : ℕ) : P ≫ (t^k : End Z) = a^k • P := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,End.mul_def,← Category.assoc,show P ≫ t = a • P from eigen h t period j,
        Linear.smul_comp,ih,smul_smul,pow_succ']
  change P ≫ ((n:ℂ)⁻¹ • ∑ k ∈ range n, (a⁻¹ ^ k) • t^k) = P
  have step (k : ℕ) : P ≫ ((a⁻¹ ^ k) • t^k : End Z) = P := by
    rw [Linear.comp_smul,e,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ nz),one_smul]
  rw [Linear.comp_smul,Preadditive.comp_sum]
  simp only [step,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

#print axioms total
#print axioms eigen
#print axioms through
#print axioms square
end MonsterRoute.OppositeTensor.Grade
