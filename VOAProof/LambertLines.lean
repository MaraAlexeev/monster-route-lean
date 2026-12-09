import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Holomorphy and order of an arithmetic progression of horizontal lines. -/
noncomputable section
namespace MonsterRoute.Torsion
open Complex Metric

abbrev disc := ball (0 : ℂ) 1
def geom (x : ℂ) := x / (1-x)^2

theorem geom_sum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun d : ℕ => (d:ℂ)*x^d) (geom x) := by
  simpa [geom,Nat.descFactorial_succ] using
    hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hx

variable {p u : ℕ} {s t : ℂ}

def stripped (p u : ℕ) (s : ℂ) (m : ℕ) (t : ℂ) :=
  s * t^(p*m) / (1-s*t^(u+p*m))^2

def lambert (p u : ℕ) (s t : ℂ) :=
  t^u * ∑' m, stripped p u s m t

theorem phase_bound (hs : ‖s‖ = 1) (ht : t ∈ disc) {k : ℕ} (hk : 0 < k) :
    ‖s*t^k‖ ≤ ‖t‖ := by
  rw [norm_mul, hs, one_mul, norm_pow]
  have h : ‖t‖ < 1 := by simpa [disc] using ht
  simpa using pow_le_pow_of_le_one (norm_nonneg t) h.le (show 1 ≤ k from hk)

theorem denom_ne (hs : ‖s‖ = 1) (ht : t ∈ disc) {k : ℕ} (hk : 0 < k) :
    1-s*t^k ≠ 0 := by
  intro eq
  have h : ‖t‖ < 1 := by simpa [disc] using ht
  have lt := (phase_bound hs ht hk).trans_lt h
  rw [← sub_eq_zero.mp eq,norm_one] at lt
  exact lt_irrefl _ lt

theorem stripped_sum (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1) :
    SummableLocallyUniformlyOn (stripped p u s) disc := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_ball
  intro K sub kc
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ => 0, summable_zero, by simp⟩
  obtain ⟨w,hw,max⟩ := kc.exists_isMaxOn hn continuous_norm.continuousOn
  have lt : ‖w‖ < 1 := by simpa [disc] using sub hw
  have small : ‖w‖^p < 1 := pow_lt_one₀ (norm_nonneg _) lt hp.ne'
  refine ⟨fun m => (‖w‖^p)^m / (1-‖w‖)^2,
    (summable_geometric_of_lt_one (by positivity) small).div_const _, ?_⟩
  intro m t ht
  have le : ‖t‖ ≤ ‖w‖ := max ht
  have den : 1-‖w‖ ≤ ‖1-s*t^(u+p*m)‖ := by
    have b := (phase_bound hs (sub ht) (show 0 < u+p*m by omega)).trans le
    have v := norm_sub_norm_le (1 : ℂ) (s*t^(u+p*m))
    rw [norm_one] at v
    linarith
  simp only [stripped, norm_div, norm_mul, norm_pow, hs, one_mul]
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by linarith) den 2)
  rw [← pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) le _

theorem stripped_hol (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1) :
    DifferentiableOn ℂ (fun t => ∑' m, stripped p u s m t) disc := by
  apply (stripped_sum hp hu hs).differentiableOn isOpen_ball
  intro m t ht
  have ne := denom_ne hs ht (show 0 < u+p*m by omega)
  unfold stripped
  fun_prop (disch := exact pow_ne_zero _ ne)

theorem lambert_sum (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1) (ht : t ∈ disc) :
    HasSum (fun m : ℕ => geom (s*t^(u+p*m))) (lambert p u s t) := by
  apply (((stripped_sum hp hu hs).summable ht).hasSum.mul_left (t^u)).congr_fun
  intro m
  unfold stripped geom
  rw [pow_add, ← mul_div_assoc]
  ring

theorem lambert_head (hp : 0 < p) (hu : 0 < u) (hs : ‖s‖ = 1) (ht : t ∈ disc) :
    lambert p u s t = geom (s*t^u) + lambert p (u+p) s t := by
  have h := (hasSum_nat_add_iff' 1).mpr (lambert_sum hp hu hs ht)
  have v := lambert_sum hp (show 0 < u+p by omega) hs ht
  have v' : HasSum (fun m : ℕ => geom (s*t^(u+p*(m+1)))) (lambert p (u+p) s t) := by
    apply v.congr_fun
    intro m
    rw [show u+p+p*m = u+p*(m+1) by ring]
  have eq := h.unique v'
  simp at eq
  exact sub_eq_iff_eq_add'.mp eq

#print axioms geom_sum
#print axioms stripped_hol
#print axioms lambert_sum
#print axioms lambert_head
end MonsterRoute.Torsion
