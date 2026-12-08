import VOA.Modularity.BlockGrowth
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Regroup absolutely convergent character products by total grade.
The comparison remaining after this lemma concerns individual traces
on finite grades. All exponents include the central charge shift. -/
noncomputable section
namespace MonsterRoute.Three
open VOA Complex
variable {I J K : Type}

structure Terms (I : Type) where
  power : I → ℂ
  coeff : I → ℂ

def Terms.Sums (a : Terms I) (z : UpperHalfPlane) (v : ℂ) : Prop :=
  HasSum (fun i => a.coeff i * exp (2*Real.pi*Complex.I*(z:ℂ)*a.power i)) v

def Terms.product (a : Terms I) (b : Terms J) : Terms (I × J) :=
  ⟨fun i => a.power i.1 + b.power i.2, fun i => a.coeff i.1 * b.coeff i.2⟩

private theorem multiply_series {f : I → ℂ} {g : J → ℂ} {u v : ℂ}
    (s : HasSum f u) (t : HasSum g v) :
    HasSum (fun i : I × J => f i.1 * g i.2) (u*v) := by
  apply HasSum.mul s t
  exact summable_mul_of_summable_norm (f := f) (g := g) s.summable.norm t.summable.norm

theorem Terms.Sums.product {a : Terms I} {b : Terms J} {z : UpperHalfPlane} {u v : ℂ}
    (s : a.Sums z u) (t : b.Sums z v) : (a.product b).Sums z (u*v) := by
  unfold Sums at *
  apply (multiply_series s t).congr_fun
  intro i
  simp only [Terms.product,mul_add,exp_add]
  ring

def pieces (χ : FormalQSeries) (h : ℂ) : Terms ℕ :=
  ⟨fun n => h+n,fun n => χ (h+n)⟩

theorem pieces_sum {χ : FormalQSeries} {h : ℂ} {z : UpperHalfPlane}
    (s : QSummableAt χ h z) : (pieces χ h).Sums z (qEvalAt χ h z) := by
  unfold QSummableAt at s
  apply (s.hasSum.mul_left (exp (2*Real.pi*Complex.I*(z:ℂ)*h))).congr_fun
  intro n
  simp only [pieces,qParam,← exp_nat_mul,mul_add,exp_add]
  rw [mul_comm (n:ℂ)]
  ring

def Terms.total (a : Terms I) (degree : I → ℕ) (n : ℕ) :=
  ∑' i : degree ⁻¹' {n}, a.coeff i

theorem Terms.Sums.regroup {a : Terms I} {z : UpperHalfPlane} {u base : ℂ}
    (s : a.Sums z u) (degree : I → ℕ) (align : ∀ i, a.power i = base + degree i) :
    HasSum (fun n => a.total degree n * exp (2*Real.pi*Complex.I*(z:ℂ)*(base+n))) u := by
  unfold Sums at s
  apply (s.tsum_fiberwise degree).congr_fun
  intro n
  rw [total,← tsum_mul_right]
  apply tsum_congr
  intro i
  have e : degree i = n := i.property
  rw [align,e]

/-- The hypotheses compare only the weight and trace of each grade.
No convergence or modular law for the product is required in addition
to the supplied convergent factors. -/
theorem read_grades [Fintype K] {z : UpperHalfPlane} {χ : FormalQSeries} {base : ℂ}
    (a : K → Terms I) (v : K → ℂ) (s : ∀ k, (a k).Sums z (v k))
    (degree : K → I → ℕ) (align : ∀ k i, (a k).power i = base + degree k i)
    (trace : ∀ n : ℕ, χ (base+n) = ∑ k, (a k).total (degree k) n) :
    ∑ k, v k = qEvalAt χ base z := by
  have r := hasSum_sum (s := Finset.univ) fun k _ => (s k).regroup (degree k) (align k)
  unfold qEvalAt
  rw [← tsum_mul_left]
  refine HasSum.tsum_eq (r.congr_fun ?_) |>.symm
  intro n
  rw [trace,← Finset.sum_mul,qParam,← exp_nat_mul,mul_add,exp_add,mul_comm (n:ℂ)]
  ring

#print axioms Terms.Sums.product
#print axioms pieces_sum
#print axioms read_grades
end MonsterRoute.Three
