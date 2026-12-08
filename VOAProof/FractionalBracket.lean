import VOA.Modularity.ExpLogBinomial
import VOA.Modularity.Twisted
import Mathlib.Algebra.Polynomial.Roots

/-! Extend the integral binomial change of coordinate to every complex
shift by polynomial identity. The commutator then has a finite expansion
in square-bracket modes, uniformly in the shift. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open VOA VOA.VertexOperatorAlgebra

theorem shifted_binomial {k : ℕ} (hk : 1 ≤ k) (t : ℂ) (r : ℕ) :
    ∑ m ∈ range (r+1), t^m / m.factorial * sqBracketCoeff k m r =
      cbinom ((k:ℂ)-1+t) r := by
  let f : Polynomial ℂ := ∑ m ∈ range (r+1),
    Polynomial.X^m * Polynomial.C ((m.factorial:ℂ)⁻¹ * sqBracketCoeff k m r)
  let g : Polynomial ℂ := (∏ i ∈ range r,
    (Polynomial.C ((k:ℂ)-1) + Polynomial.X - Polynomial.C (i:ℂ))) *
      Polynomial.C ((r.factorial:ℂ)⁻¹)
  have ef (x) : f.eval x = ∑ m ∈ range (r+1), x^m / m.factorial * sqBracketCoeff k m r := by
    simp [f,Polynomial.eval_finsetSum,div_eq_mul_inv,mul_assoc]
  have eg (x) : g.eval x = cbinom ((k:ℂ)-1+x) r := by
    simp [g,cbinom,Polynomial.eval_prod,div_eq_mul_inv]
  have eq : f = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono
    rintro _ ⟨d,rfl⟩
    change f.eval _ = g.eval _
    rw [ef,eg,sum_pow_div_factorial_mul_sqBracketCoeff hk,cbz_apply_nonneg _ (by positivity),
      Int.toNat_natCast]
    change cbinom (((k:ℤ)-1+d:ℤ):ℂ) r = _
    push_cast
    rfl
  rw [← ef,eq,eg]

variable {A : Type} [AddCommGroup A] [Module ℂ A] (V : VertexOperatorAlgebra A)

theorem bracket_sum (u v : A) (k m K : ℕ)
    (cut : ∀ i : ℤ, (K:ℤ) ≤ i → V.smul u i v = 0) :
    vSqZ V u k m v = ∑ i ∈ range K, sqBracketCoeff k m i • V.smul u i v := by
  rw [vSqZ_natCast,vSqHom_apply]
  let s := (range K).image (fun i : ℕ => (i:ℤ))
  rw [finsum_eq_sum_of_support_subset _ (s := s),Finset.sum_image (by
    exact (Int.ofNat_injective).injOn)]
  · simp [sqCoeffZ,mode]
    rfl
  intro i hi
  change sqCoeffZ k m i • V.smul u i v ≠ 0 at hi
  by_cases neg : i < 0
  · exact False.elim (hi (by rw [sqCoeffZ_of_neg _ _ neg,zero_smul]))
  by_cases big : (K:ℤ) ≤ i
  · exact False.elim (hi (show sqCoeffZ k m i • V.smul u i v = 0 by rw [cut i big,smul_zero]))
  exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩

theorem bracket_expansion (u v : A) {k : ℕ} (hk : 1 ≤ k) (t : ℂ) (K : ℕ)
    (cut : ∀ i : ℤ, (K:ℤ) ≤ i → V.smul u i v = 0) :
    ∑ i ∈ range K, cbinom ((k:ℂ)-1+t) i • V.smul u i v =
      ∑ m ∈ range K, (t^m / m.factorial) • vSqZ V u k m v := by
  simp_rw [bracket_sum V u v k _ K cut,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s := range K) (t := range K)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← shifted_binomial hk,← Finset.sum_smul]
  congr 1
  refine Finset.sum_subset (range_mono (mem_range.mp hi)) ?_
  intro m _ hm
  rw [sqBracketCoeff_eq_zero_of_lt _ (by simp at hm; omega),mul_zero]

#print axioms shifted_binomial
#print axioms bracket_expansion
end MonsterRoute.Heat
