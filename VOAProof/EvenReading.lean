import SignReading

/-! For a fixed first state of weight two the ordinary three-term
relation survives on a twisted lowest space. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra Module Fractional Canonical.ZhuTest
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} (s : Sample g 2)
local notation "Y" => s.twist.YM
local notation "w" => V.conformalVector

local notation "F" => value s

private theorem choose_cut (i : ℕ) (hi : 3 ≤ i) : cbinom 2 i = 0 := by
  unfold cbinom
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show 2 < i by omega)) (by norm_num),zero_div]

theorem even_series (sq : g^2 = 1) {x y d} (hx : x ∈ V.grading 2) (hy : y ∈ V.grading d)
    (fix : g x = x) (l : ℤ) (neg : l < 0) :
    F (V.smul x l y) + 2 * F (V.smul x (l+1) y) + F (V.smul x (l+2) y) =
      s.read (Y x (2*l+4) (Y y (2*d-2*l-4) s.x)) := by
  let m := 2*d-2*l-4
  have h := s.twist.jacobi 0 x (Twist.fixed_eigen fix) y s.x l 4 m (by decide)
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat,show (4:ℂ)/2 = 2 by norm_num] at h
  rw [finsum_eq_single _ (0:ℤ),finsum_eq_sum_of_support_subset _ (s := Finset.range 3)] at h
  · rw [zero_mul,sub_zero,sub_zero,add_zero,add_zero,cbz_zero,mul_one,
      show negOnePow 0 = 1 by simp [negOnePow],one_smul,
      Twist.above s.twist sq hx s.low s.mem 4 (by decide),map_zero,smul_zero,sub_zero] at h
    have e := congrArg s.read h.symm
    rw [map_sum] at e
    have t : ∑ i ∈ Finset.range 3, cbinom 2 i * F (V.smul x (l+i) y) =
        s.read (Y x (2*l+4) (Y y m s.x)) := by
      rw [mul_comm 2 l]
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      rw [eval s (V.smul_mem_grading hx hy _),map_smul,smul_eq_mul,
        show 2*(2+d-(l+(i:ℤ))-1)-2 = 4+m-i*2 by unfold m; ring]
    norm_num [Finset.sum_range_succ,cbinom,Finset.prod_range_succ,Nat.factorial] at t
    linear_combination t
  · intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun e => hi (by simp [choose_cut i e]))
  intro i hi
  by_cases n : i < 0
  · rw [cbz_apply_neg _ n,mul_zero,zero_smul]
  rw [Twist.above s.twist sq hy s.low s.mem _ (by unfold m; omega),
    Twist.above s.twist sq hx s.low s.mem _ (by omega)]
  simp

theorem even_pole (sq : g^2 = 1) {x y} (hx : x ∈ V.grading 2) (hy : y ∈ V.grading 2)
    (fix : g x = x) : F (pole V x y) = 0 := by
  have t := even_series s sq hx hy fix (-3) (by decide)
  rw [Twist.above s.twist sq hy s.low s.mem _ (by decide),map_zero,map_zero] at t
  simpa [pole] using t

#print axioms even_pole
end MonsterRoute.Involutions
