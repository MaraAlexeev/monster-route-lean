import ShellAverage
import Mathlib.Algebra.MvPolynomial.Funext

/-! The quintic interpolation identities hold with polynomial-valued
test coordinates. The integral Conway grid is Zariski dense. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.IntegralLattice VOA.LatGen VOA.Moonshine GriessDictionary Kissing MvPolynomial
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
local notation "J" => Fin (rank leech)

private def coord (a : J) : leech.carrier →+ ℂ where
  toFun x := chargeCoord leech x a
  map_zero' := chargeCoord_zero leech a
  map_add' x y := chargeCoord_add leech x y a

private def grid (a : J) : MvPolynomial (Fin 24) ℂ :=
  ∑ i, C (chargeCoord leech (conwayAxis i) a) * X i

private theorem grid_eval (z : Fin 24 → ℤ) (a : J) :
    eval (fun i => (z i : ℂ)) (grid a) =
      chargeCoord leech (∑ i, z i • conwayAxis i) a := by
  change _ = coord a _
  simp only [grid,map_sum,map_mul,eval_C,eval_X,map_zsmul,zsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem on_grid {p q : MvPolynomial (Fin 24) ℂ}
    (h : ∀ z : Fin 24 → ℤ, eval (fun i => (z i : ℂ)) p = eval (fun i => (z i : ℂ)) q) :
    p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℂ))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  choose z hz using fun i => (show ∃ k : ℤ, (k : ℂ) = x i from hx i (Set.mem_univ i))
  rw [← show (fun i => (z i : ℂ)) = x from funext hz]
  exact h z

variable {R : Type} [CommRing R] [Algebra ℂ R]

private theorem grid_onto (y : J → R) :
    ∃ t : Fin 24 → R, ∀ a, aeval t (grid a) = y a := by
  let c (a : J) (i : Fin 24) := chargeCoord leech (conwayAxis i) a
  let f := algebraMap ℂ R
  have orth (a b : J) : ∑ i, c a i * c b i = if a = b then 8 else 0 := by
    have t := congrArg (fun M : Matrix J J ℂ => M a b) conwayFrame_mul_transpose
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
      smul_eq_mul,mul_ite,mul_one,mul_zero,conwayFrame,Matrix.of_apply,c] using t
  refine ⟨fun i => ∑ b, f (c b i * (8 : ℂ)⁻¹) * y b,fun a => ?_⟩
  simp only [grid,map_sum,map_mul,aeval_C,aeval_X,Finset.mul_sum]
  rw [Finset.sum_comm]
  change ∑ b, ∑ i, f (c a i) * (f (c b i) * f (8 : ℂ)⁻¹ * y b) = _
  simp only [← mul_assoc,← map_mul,← Finset.sum_mul,← map_sum,orth,ite_mul,
    mul_inv_cancel₀ (by norm_num : (8 : ℂ) ≠ 0),zero_mul,apply_ite,map_one,map_zero,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def direction (x : leech.carrier) (y : J → R) : R :=
  ∑ a, algebraMap ℂ R (chargeCoord leech x a) * y a

theorem transfer_moment (S : System leech) (y : J → R) (n k : ℕ)
    (h : ∀ x, S.M x (2*n) = (k : ℚ) * Kissing.Q (L := leech) x ^ n) :
    ∑ i, direction (S.v i) y ^ (2*n) = (k : R) * (∑ a, y a ^ 2)^n := by
  have poly : (∑ i, (∑ a, C (chargeCoord leech (S.v i) a) * grid a)^(2*n)) =
      (k : MvPolynomial (Fin 24) ℂ) * (∑ a, grid a ^ 2)^n := by
    apply on_grid
    intro z
    simp only [map_sum,map_mul,map_pow,map_natCast,eval_C,grid_eval]
    let x := ∑ i, z i • conwayAxis i
    have t := congrArg (Rat.cast : ℚ → ℂ) (h x)
    simp only [System.M,Kissing.Q,Kissing.B,Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,
      Rat.cast_intCast,Rat.cast_natCast] at t
    simp only [sq,sum_chargeCoord leech leech_posDef]
    exact t
  obtain ⟨t,ht⟩ := grid_onto y
  have e := congrArg (aeval t) poly
  simp only [map_sum,map_mul,map_pow,map_natCast,aeval_C,ht] at e
  exact e

theorem polynomial_moments (S : System leech) (y : J → R) :
    (∑ i, direction (S.v i) y ^ 2) = 16380 * (∑ a, y a ^ 2) ∧
    (∑ i, direction (S.v i) y ^ 4) = 7560 * (∑ a, y a ^ 2)^2 ∧
    (∑ i, direction (S.v i) y ^ 6) = 5400 * (∑ a, y a ^ 2)^3 := by
  refine ⟨?_,?_,?_⟩
  · simpa using transfer_moment S y 1 16380 (fun x => by simpa using (S.moments x).1)
  · simpa using transfer_moment S y 2 7560 (fun x => by simpa using (S.moments x).2.1)
  · simpa using transfer_moment S y 3 5400 (fun x => by simpa using (S.moments x).2.2.1)

#print axioms polynomial_moments
end MonsterRoute.Canonical.ZhuTest
