import SeriesReading
import LambertLimit

/-! Group repeated terms by their total delay. The strict lower bound
on the delay makes each formal coefficient a finite sum. -/
noncomputable section
namespace MonsterRoute.Heat
open Filter Topology Finset
open scoped BigOperators
set_option maxHeartbeats 850000

open PowerSeries
def delay (d : ℕ → ℕ) (p : ℕ × ℕ) := d p.1 * (p.2+1)
def box (k : ℕ) := range k ×ˢ range k

theorem in_box {d : ℕ → ℕ} (hd : ∀ i, i < d i) {p : ℕ × ℕ} {k : ℕ}
    (h : delay d p ≤ k) : p ∈ box k := by
  have t := hd p.1
  unfold delay at h
  have a := Nat.le_mul_of_pos_right (d p.1) (Nat.succ_pos p.2)
  have b := Nat.le_mul_of_pos_left (p.2+1) (by omega : 0 < d p.1)
  exact mem_product.mpr ⟨mem_range.mpr (t.trans_le (a.trans h)),mem_range.mpr (b.trans h)⟩

def repeats (d : ℕ → ℕ) (a : ℕ → ℂ) : Series := PowerSeries.mk fun k =>
  ∑ p ∈ box k, if delay d p = k then a p.1 else 0

theorem repeats_reads {d : ℕ → ℕ} (hd : ∀ i, i < d i) (a : ℕ → ℂ) (q z : ℂ)
    (h : HasSum (fun p : ℕ × ℕ => a p.1 * q ^ delay d p) z) : reads q (repeats d a) z := by
  classical
  refine (h.tsum_fiberwise (delay d)).congr_fun (fun k => ?_)
  rw [repeats,coeff_mk,Finset.sum_mul]
  rw [_root_.tsum_subtype _ (fun p => a p.1 * q ^ delay d p)]
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,ite_mul,zero_mul]
  rw [tsum_eq_sum (s := box k) (fun p hp => ite_eq_right (fun e => hp (in_box hd (le_of_eq e))))]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rename_i e
    rw [e]
  · rfl

theorem coeff_box {d : ℕ → ℕ} (hd : ∀ i, i < d i) (a : ℕ → ℂ) {m k : ℕ} (le : m ≤ k) :
    coeff m (repeats d a) = ∑ p ∈ box k, if delay d p = m then a p.1 else 0 := by
  rw [repeats,coeff_mk]
  refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp => ite_eq_right fun e => hp (in_box hd e.le))
  simp only [box,mem_product,mem_range] at hp ⊢
  omega

theorem coeff_convolution {d : ℕ → ℕ} (hd : ∀ i, i < d i) (a : ℕ → ℂ) (w : Series) (k : ℕ) :
    coeff k (repeats d a * w) =
      ∑ p ∈ box k, if delay d p ≤ k then a p.1 * coeff (k-delay d p) w else 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (repeats d a) * coeff j w)]
  have eq (i) (hi : i ∈ range (k+1)) :
      coeff i (repeats d a) * coeff (k-i) w =
      ∑ p ∈ box k, if delay d p = i then a p.1 * coeff (k-i) w else 0 := by
    rw [coeff_box hd a (show i ≤ k by simpa using hi),Finset.sum_mul]
    simp only [ite_mul,zero_mul]
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp

#print axioms repeats_reads
#print axioms coeff_convolution
end MonsterRoute.Heat
