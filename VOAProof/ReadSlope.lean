import LambertRotation
import AxisExchange

/-! Identify the Fourier rows with the scalar series of the Ward equations.
At zero shift the omitted endpoint has zero weight. At positive shift its
contribution cancels exactly against the simple pole. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem wave_sum {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (m : ℕ) :
    HasSum (wave b m x) (lambert b (m+1) x : ℂ) := by
  have h := term_sum hb hx (m+1)
  have t := h.prod_symm.prod.hasSum
  rw [lambert,← h.tsum_comm]
  refine (Complex.ofRealCLM.hasSum t).congr_fun (fun l => ?_)
  exact (Complex.ofReal_tsum (fun n => term b (m+1) x n l)).symm

theorem wave_zero {x : ℝ} (hx : 0 < x) (m : ℕ) : wave 0 m x = wave 1 m x := by
  funext l
  let f := fun n => (term 0 (m+1) x n l : ℂ)
  have shift (n : ℕ) : f (n+1) = (term 1 (m+1) x n l : ℂ) := by simp [f,term]
  have h : Summable f := by
    apply (summable_nat_add_iff 1).mp
    exact (Complex.ofRealCLM.hasSum
      (((term_sum one_pos hx (m+1)).prod_symm.prod_factor l).hasSum)).summable.congr
        (fun n => (shift n).symm)
  change (∑' n, f n) = _
  rw [h.tsum_eq_zero_add,show f 0 = 0 by simp [f,term],zero_add]
  exact tsum_congr shift

theorem first_term {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (p : ℕ) :
    lambert a p x = (∑' l, term a p x 0 l) + lambert (1+a) p x := by
  unfold lambert
  have t : Summable (fun n => ∑' l, term a p x n l) := (term_sum ha hx p).prod
  rw [t.tsum_eq_zero_add]
  congr 1
  exact tsum_congr fun n => tsum_congr fun l => by simp [term,add_assoc]

theorem shift_lambert {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (m : ℕ) :
    lambert a (m+1) x =
      lambert (1+a) (m+1) x - a * lambert (1+a) m x + a * lambert a m x := by
  have e : (∑' l, term a (m+1) x 0 l) = a * ∑' l, term a m x 0 l := by
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by simp only [term,pow_succ,Nat.cast_zero,zero_add]; ring
  rw [first_term ha hx (m+1),first_term ha hx m,e]
  ring

theorem at_origin (m : ℕ) : constantTerm m 0 = cusp m := by
  rw [constantTerm,Complex.ofReal_zero,bern,Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero,eq_ratCast,cusp]
  split
  next h =>
    rw [zhuG_zero,show 2*(m/2+1) = m+2 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have t : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
    field_simp
    ring
  next h =>
    rw [bernoulli_eq_zero_of_odd (by rw [Nat.odd_iff]; omega) (by omega)]
    simp

theorem constant_shift (m : ℕ) (b : ℝ) :
    constantTerm m b = cusp m - (correction m).eval (b:ℂ) := by
  rw [← at_origin]
  simp only [constantTerm,bern,Complex.ofReal_zero,correction,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_C]
  ring

#print axioms constant_shift
end MonsterRoute.Heat.Twining
end

/-! The shift of the positive half leaves one endpoint. Its
contribution is precisely the simple-pole correction. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem cold_read (r : Fin N) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∃ C D : ℂ, HasSum (wave (back r) m (dual x)) C ∧
      HasSum (wave (shift r) m (dual x)) D ∧
      coldCoeff r hx m = total m (shift r) C D := by
  have hy := dual_pos hx
  have e : ((shift r):ℂ) = (r.val:ℂ)/N := by unfold shift; push_cast; rfl
  have hl : 0 < 1-shift r := sub_pos.mpr (bounds r).2
  unfold coldCoeff
  rw [evaluate_coefficient,← e,← constant_shift]
  by_cases live : 0 < r.val
  · have ha : 0 < shift r := (near r live).pos
    rw [back,ite_eq_right live.ne']
    refine ⟨_,_,wave_sum hl hy m,wave_sum ha hy m,?_⟩
    rw [shortValue,dite_eq_left live,eval_simple,total,thermal,paired,
      shift_lambert ha hy]
    simp only [plainValue,Offset.left,near,one_pow]
    push_cast
    ring
  · have z : r.val = 0 := by omega
    have w := wave_sum one_pos hy m
    rw [← wave_zero hy] at w
    rw [back,ite_eq_left z,show shift r = 0 by simp [shift,z]]
    refine ⟨_,_,w,w,?_⟩
    simp only [total,thermal,paired,sub_zero,add_zero,zero_mul,Complex.ofReal_zero]
    push_cast
    ring

#print axioms cold_read
end MonsterRoute.Heat.Twining
end

/-! Read the inserted row by first summing the translates, then
summing over windings. The absolute majorant forgets the phase. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

def weightedWave (a : ℂ) (m : ℕ) (x : ℝ) (p : ℕ × ℕ) :=
  a^(p.1+1) * (term 1 (m+1) x p.2 p.1 : ℂ)

theorem weighted_sum {a : ℂ} (unit : ‖a‖ = 1) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Summable (weightedWave a m x) := by
  apply Summable.of_norm_bounded ((term_sum one_pos hx (m+1)).prod_symm.norm)
  intro p
  simp [weightedWave,norm_pow,unit,Function.uncurry]

theorem winding_sum {a : ℂ} (unit : ‖a‖ = 1) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    HasSum (fun l => a^(l+1) * wave 0 m x l) (∑' p, weightedWave a m x p) := by
  have h := weighted_sum unit hx m
  rw [h.tsum_prod,wave_zero hx]
  refine h.prod.hasSum.congr_fun (fun l => ?_)
  unfold wave
  rw [← tsum_mul_left]
  rfl

theorem winding_value (s : Side N) (pn : 0 < N) (one : s.b = 1)
    {a : ℂ} (unit : ‖a‖ = 1) (ε : ℂ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    evaluate N hx (side s pn unit ε m) =
      ε^m / m.factorial * ∑' p, weightedWave a m x p := by
  have h := (weighted_sum unit hx m).hasSum.mul_left (ε^m / m.factorial)
  refine HasSum.unique (at_reads hx (side s pn unit ε m))
    (repeats_reads s.large a _ _ _ (((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h).congr_fun ?_))
  rintro ⟨n,l⟩
  rw [s.geometric pn]
  change a^(l+1) * weight s ε m n * _ = ε^m / m.factorial * weightedWave a m x (l,n)
  simp only [weightedWave,weight,one,term]
  push_cast
  rw [mul_pow]
  ring

theorem hot_read (pn : 0 < N) (j : ℕ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    let a := Fractional.root N ^ j
    ∃ A B : ℂ, HasSum (fun l => a^(l+1) * wave 0 m x l) A ∧
      HasSum (fun l => a⁻¹^(l+1) * wave 0 m x l) B ∧
      inserted pn j hx m = total m 0 A B := by
  have u := phase_unit pn j
  have v : ‖(Fractional.root N ^ j)⁻¹‖ = 1 := by rw [norm_inv,u,inv_one]
  refine ⟨_,_,winding_sum u hx m,winding_sum v hx m,?_⟩
  rw [inserted,coeffAt,map_add,winding_value _ _ (by simp [Offset.left,shift]),
    winding_value _ _ (by simp [Offset.right,shift]),total,at_origin,one_pow]
  ring

#print axioms hot_read
end MonsterRoute.Heat.Twining
end

/-! Read the lowest weight of any irreducible lowest twist from
the untwisted character with insertion. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset Periods

theorem phase_match [NeZero N] (j : ℕ) (r : Fin N) (h : ((r.val:ℤ)+j)%N = 0) :
    Periods.phase N r.val = Fractional.root N ^ j := by
  have d : N ∣ r.val+j := by exact_mod_cast Int.dvd_of_emod_eq_zero h
  have t := (Periods.primitive.pow_eq_one_iff_dvd _).mpr d
  rw [pow_add] at t
  rw [Periods.phase,Fractional.root,neg_div,Complex.exp_neg,inv_pow]
  exact eq_inv_of_mul_eq_one_left t

theorem dual_points {x : ℝ} (hx : 0 < x) : point x * point (dual x) = -1 := by
  unfold point dual
  push_cast
  have p : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have t : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp
  linear_combination Complex.I_sq

theorem lambert_rotation (N : ℕ) : LambertRotation N := by
  intro j r h x hx m ok
  let : NeZero N := ⟨r.pos.ne'⟩
  obtain ⟨A,B,a,b,e⟩ := hot_read r.pos j hx m
  obtain ⟨C,D,c,d,f⟩ := cold_read r hx m
  rw [← phase_match j r h] at a b
  rw [pull,e,f]
  exact axis_exchange r m ok hx (dual_pos hx) (dual_points hx) a b c d

theorem lowest_from_insertion (s : Sample g N) (pos : 0 < N) (per : g^N = 1)
    (sr : StronglyRational V) (hol : Holomorphic V) (charge : V.centralCharge = 24) :
    ∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ i, analyticValue (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩))
        (nome 1 (x i)) ≠ 0) ∧
      Tendsto (fun i => scale (x i)^2 *
        (logSlope (characterDisk sr g (isOfFinOrder_iff_pow_eq_one.mpr ⟨N,pos,per⟩)) (x i) - 1))
        atTop (𝓝 (s.w-1)) :=
  slope_of_rotation s pos per sr hol charge
    (rotates_of_lambert (lambert_rotation N) s pos per sr hol)

#print axioms lambert_rotation
#print axioms lowest_from_insertion
end MonsterRoute.Heat.Twining
end
