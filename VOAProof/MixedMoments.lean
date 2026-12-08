import PolynomialMoments
import ShortExpansion

/-! Polarize in the polynomial ring itself. Only the two mixed
fourth moments and the mixed second moment are needed. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.LatGen VOA.Moonshine AutMonster GriessDictionary SigmaTop
open VOA.IntegralLattice HeisenbergN Kissing
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
local notation "J" => Fin (rank leech)
local notation "P" => FockN (rank leech)

open MvPolynomial

def osc (r : ℕ) (a : J) : P := X (r-1,a)
def contraction (r s : ℕ) : P := ∑ a, osc r a * osc s a
def along (x : leech.carrier) (r : ℕ) := vVar leech x (r-1)

theorem contraction_comm (r s) : contraction r s = contraction s r :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dir_osc (x r) : direction x (osc r) = along x r := by
  simp only [direction,along,vVar,osc,Algebra.smul_def]

private theorem dir_shift (x r s) (t : P) :
    direction x (fun a => osc r a + t * osc s a) = along x r + t * along x s := by
  rw [← dir_osc,← dir_osc]
  simp only [direction,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

private theorem dot_shift (r s) (t : P) :
    (∑ a, (osc r a + t * osc s a)^2) =
      contraction r r + 2*t*contraction r s + t^2*contraction s s := by
  simp only [contraction,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (S : System leech)
local notation "d" => contraction

private theorem diag (r : ℕ) :
    (∑ i, along (S.v i) r ^ 2) = 16380 * d r r ∧
    (∑ i, along (S.v i) r ^ 4) = 7560 * (d r r)^2 ∧
    (∑ i, along (S.v i) r ^ 6) = 5400 * (d r r)^3 := by
  simpa only [dir_osc,contraction,sq] using polynomial_moments S (osc r)

private theorem shifted (r s : ℕ) (t : P) :
    (∑ i, (along (S.v i) r + t * along (S.v i) s)^2) =
      16380 * (d r r + 2*t*d r s + t^2*d s s) ∧
    (∑ i, (along (S.v i) r + t * along (S.v i) s)^4) =
      7560 * (d r r + 2*t*d r s + t^2*d s s)^2 := by
  have h := polynomial_moments S (fun a => osc r a + t * osc s a)
  simp only [dir_shift,dot_shift] at h
  exact ⟨h.1,h.2.1⟩

theorem mix_two (r s) :
    ∑ i, along (S.v i) r * along (S.v i) s = 16380 * d r s := by
  apply mul_left_cancel₀ (by norm_num : (2 : P) ≠ 0)
  calc
    _ = (∑ i, (along (S.v i) r + 1 * along (S.v i) s)^2) -
        (∑ i, along (S.v i) r ^ 2) - ∑ i, along (S.v i) s ^ 2 := by
          simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [(shifted S r s 1).1,(diag S r).1,(diag S s).1]; ring

theorem mix_four (r s) :
    ∑ i, along (S.v i) r ^ 2 * along (S.v i) s ^ 2 =
      2520 * (d r r * d s s + 2 * d r s ^ 2) := by
  apply mul_left_cancel₀ (by norm_num : (12 : P) ≠ 0)
  calc
    _ = (∑ i, (along (S.v i) r + 1 * along (S.v i) s)^4) +
        (∑ i, (along (S.v i) r + (-1) * along (S.v i) s)^4) -
        2 * (∑ i, along (S.v i) r ^ 4) - 2 * ∑ i, along (S.v i) s ^ 4 := by
          simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [(shifted S r s 1).2,(shifted S r s (-1)).2,(diag S r).2.1,(diag S s).2.1]
      ring

theorem mix_cube (r s) :
    ∑ i, along (S.v i) r ^ 3 * along (S.v i) s = 7560 * d r r * d r s := by
  apply mul_left_cancel₀ (by norm_num : (24 : P) ≠ 0)
  calc
    _ = 6 * (∑ i, (along (S.v i) r + 1 * along (S.v i) s)^4) -
        2 * (∑ i, (along (S.v i) r + (-1) * along (S.v i) s)^4) -
        (∑ i, (along (S.v i) r + 2 * along (S.v i) s)^4) -
        3 * (∑ i, along (S.v i) r ^ 4) + 12 * ∑ i, along (S.v i) s ^ 4 := by
          simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [(shifted S r s 1).2,(shifted S r s (-1)).2,(shifted S r s 2).2,
        (diag S r).2.1,(diag S s).2.1]
      ring

theorem mix_six (r) : ∑ i, along (S.v i) r ^ 6 = 5400 * (d r r)^3 := (diag S r).2.2

#print axioms mix_two
#print axioms mix_four
#print axioms mix_cube
#print axioms mix_six
end MonsterRoute.Canonical.ZhuTest
