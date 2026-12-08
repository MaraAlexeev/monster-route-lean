import Divergence

/-! Five exact even moments of the 98280 lines. In each identity the
test vector is arbitrary. No transitivity assumption enters. -/
noncomputable section
namespace MonsterRoute.Canonical.Kissing
open MvPolynomial
variable {L : Lat} (S : System L)
local notation "dot" => B (L := L)
local notation "sq" => Q (L := L)

def System.M (y : L.carrier) (n : ℕ) := ∑ i, dot (S.v i) y ^ n

private theorem quint (y : L.carrier) (m k : ℕ) (deg : m+2*k=5) :
    (4:ℚ)^k * (4*S.M y (m+5) + (-(5*sq y))*S.M y (m+3) + (sq y)^2*S.M y (m+1)) =
    2880 * ((sq y)^m * (sq y)^k) := by
  have h : ((S.lin (L.form y))^m * S.quad^k).IsHomogeneous 5 := by
    rw [← deg]
    simpa only [one_mul] using ((S.lin_h (L.form y)).pow m).mul (S.quad_h.pow k)
  have t := S.interpolate _ h y
  have a (i) : (L.form y (S.v i) : ℚ) = dot (S.v i) y := congrArg Int.cast (L.isSymm.eq _ _)
  have b (i) : sq (S.v i) = 4 := by simp [Q,B,S.norm]
  simp only [map_mul,map_pow,S.lin_eval,S.quad_eval,a,b] at t
  unfold System.M
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t
  simp only [K,pow_add]
  ring

private theorem quart (y : L.carrier) (m k : ℕ) (deg : m+2*k=4) :
    (4:ℚ)^k * (70*S.M y (m+4) + (-(56*sq y))*S.M y (m+2) + (4*(sq y)^2)*S.M y m) =
    80640 * ((sq y)^m * (sq y)^k) := by
  have h : ((S.lin (L.form y))^m * S.quad^k).IsHomogeneous 4 := by
    rw [← deg]
    simpa only [one_mul] using ((S.lin_h (L.form y)).pow m).mul (S.quad_h.pow k)
  have t := S.divergence _ h y
  have a (i) : (L.form y (S.v i) : ℚ) = dot (S.v i) y := congrArg Int.cast (L.isSymm.eq _ _)
  have b (i) : sq (S.v i) = 4 := by simp [Q,B,S.norm]
  simp only [map_mul,map_pow,S.lin_eval,S.quad_eval,a,b] at t
  unfold System.M
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) t
  simp only [D,pow_add]
  ring

set_option maxHeartbeats 1000000 in
theorem System.moments (y : L.carrier) :
    S.M y 2 = 16380 * sq y ∧
    S.M y 4 = 7560 * (sq y)^2 ∧
    S.M y 6 = 5400 * (sq y)^3 ∧
    S.M y 8 = 5040 * (sq y)^4 ∧
    S.M y 10 = 5670 * (sq y)^5 := by
  by_cases z : y = 0
  · simp [z,System.M,Q,B]
  have nz : sq y ≠ 0 := Int.cast_ne_zero.mpr (S.geo.2.2.1 _ z).ne'
  have a := quart S y 0 2 rfl
  have b := quart S y 2 1 rfl
  have c := quint S y 1 2 rfl
  have d := quint S y 3 1 rfl
  have e := quint S y 5 0 rfl
  have zero : S.M y 0 = 98280 := by simp [System.M,S.card]
  norm_num [zero] at a b c d e
  have m2 : S.M y 2 = 16380 * sq y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination (10/117) * (b/4 - 35*c/32 - 9*(sq y)*a/320)
  have m4 : S.M y 4 = 7560 * (sq y)^2 := by
    rw [m2] at a
    linear_combination a/1120
  have m6 : S.M y 6 = 5400 * (sq y)^3 := by
    rw [m2,m4] at c
    linear_combination c/64
  have m8 : S.M y 8 = 5040 * (sq y)^4 := by
    rw [m4,m6] at d
    linear_combination d/16
  refine ⟨m2,m4,m6,m8,?_⟩
  rw [m6,m8] at e
  linear_combination e/4

#print axioms System.moments
end MonsterRoute.Canonical.Kissing
