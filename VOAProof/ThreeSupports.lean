import ThreeForms
import ThreeLabels
import RecoverSplit

/-! Fourier evaluation of precisely the three maximal isotropic supports. -/
noncomputable section
namespace MonsterRoute.Three
open MonsterRoute.Torsion Finset AddChar
variable {p : ℕ} [Fact p.Prime]
abbrev Chart (p : ℕ) := ZMod p → ZMod p → ℂ
def fourier (A : Chart p) (x : Plane p) := traceRow A x.1 x.2

def diagTwo (A B : Chart p) := ∑ a, ∑ j, A a j * B a (-j)
def diagThree (A B C : Chart p) := ∑ a, ∑ j, ∑ k, A a j * B a k * C a (-(j+k))
def planeThree (A B C : Chart p) :=
  ∑ a, ∑ c, ∑ k, A a (-k) * B c (-k) * C (a+c) k

private theorem coeff (A : Chart p) (a j : ZMod p) :
    ∑ b, ZMod.stdAddChar (b*j) * traceRow A a b = (p:ℂ) * A a (-j) := by
  simpa only [neg_neg] using extract A a (-j)

theorem pair_table (A B : Chart p) :
    pair (fourier A) (fourier B) = (p:ℂ)*diagTwo A B := by
  rw [pair,Fintype.sum_prod_type,diagTwo,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ∑ b, traceRow A a b * traceRow B a b = _
  conv_lhs => enter [2,b,1]; unfold traceRow
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (ZMod.stdAddChar _) (A a j),mul_assoc,← mul_sum,coeff]
  ring

theorem point_table (A B C : Chart p) :
    point (fourier A) (fourier B) (fourier C) = (p:ℂ)*diagThree A B C := by
  rw [point,Fintype.sum_prod_type,diagThree,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ∑ b, traceRow A a b * traceRow B a b * traceRow C a b = _
  conv_lhs => enter [2,b,1]; unfold traceRow
  simp only [sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h (b : ZMod p) :
      ZMod.stdAddChar (b*j)*A a j * (ZMod.stdAddChar (b*k)*B a k) * traceRow C a b =
        (A a j*B a k) * (ZMod.stdAddChar (b*(j+k))*traceRow C a b) := by
    rw [mul_add,map_add_eq_mul]
    ring
  simp_rw [h,← mul_sum,coeff]
  ring

private theorem plane_slice (A B C : Chart p) (a c : ZMod p) :
    ∑ b, ∑ d, traceRow A a b * traceRow B c d * traceRow C (a+c) (b+d) =
      (p:ℂ)^2 * ∑ k, A a (-k) * B c (-k) * C (a+c) k := by
  conv_lhs => enter [2,b,2,d,2]; unfold traceRow
  simp only [mul_sum]
  conv_lhs => enter [2,b]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have h (b d : ZMod p) :
      traceRow A a b * traceRow B c d * (ZMod.stdAddChar ((b+d)*k)*C (a+c) k) =
        ((ZMod.stdAddChar (b*k)*traceRow A a b) *
          (ZMod.stdAddChar (d*k)*traceRow B c d)) * C (a+c) k := by
    rw [add_mul,map_add_eq_mul]
    ring
  simp_rw [h,← sum_mul,← mul_sum,← sum_mul,coeff]
  ring

theorem graph_table (A B C : Chart p) :
    graph (fourier A) (fourier B) (fourier C) = (p:ℂ)^2 * planeThree A B C := by
  simp only [graph,Fintype.sum_prod_type,planeThree,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum]
  exact plane_slice A B C a c

#print axioms pair_table
#print axioms point_table
#print axioms graph_table
end MonsterRoute.Three
