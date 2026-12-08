import TurnTemperature
import Mathlib.NumberTheory.BernoulliPolynomials
import PeriodIdentity

/-! The centered double pole has a simple finite difference in
its offset. The antiderivatives of powers are Bernoulli polynomials.
Matching at natural offsets therefore proves the complex identity. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Finset VOA
set_option maxHeartbeats 1100000

def correction (m : ℕ) : Polynomial ℂ :=
  let B := (Polynomial.bernoulli (m+2)).map (algebraMap ℚ ℂ)
  (B - Polynomial.C (B.eval 0)) *
    Polynomial.C ((((m:ℂ)+2) * m.factorial)⁻¹)

theorem correction_zero (m : ℕ) : (correction m).eval 0 = 0 := by simp [correction]

theorem correction_step (m n : ℕ) :
    (correction m).eval ((n:ℂ)+1) = (correction m).eval (n:ℂ) + (n:ℂ)*((n:ℂ)^m / m.factorial) := by
  let B := Polynomial.bernoulli (m+2)
  have eq (x : ℚ) :
      (B.map (algebraMap ℚ ℂ)).eval ((algebraMap ℚ ℂ) x) =
        (algebraMap ℚ ℂ) (B.eval x) := by rw [Polynomial.eval_map_apply]
  have t := congrArg (algebraMap ℚ ℂ) (Polynomial.bernoulli_eval_one_add (m+2) (n:ℚ))
  change (algebraMap ℚ ℂ) (B.eval _) = (algebraMap ℚ ℂ) (B.eval _ + _) at t
  rw [map_add,← eq,← eq] at t
  push_cast at t
  rw [add_comm (1:ℂ)] at t
  unfold correction
  dsimp only
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C]
  rw [t]
  have h : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show m+2 ≠ 0 by omega)
  have k : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  unfold B
  norm_num
  field_simp
  ring

def binomialPoly (b : ℂ) (i : ℕ) : Polynomial ℂ :=
  (∏ j ∈ range i, (Polynomial.C b + Polynomial.X - Polynomial.C (j:ℂ))) *
    Polynomial.C ((i.factorial:ℂ)⁻¹)

theorem binomial_eval (b x : ℂ) (i : ℕ) :
    (binomialPoly b i).eval x = cbinom (b+x) i := by
  simp [binomialPoly,cbinom,Polynomial.eval_prod,div_eq_mul_inv]

theorem binomial_int (b : ℤ) (i : ℕ) : cbinom (b:ℂ) i = cbz b i := by
  rw [cbz_apply_nonneg b (by positivity),Int.toNat_natCast]
  rfl

theorem circle_step {D : ℕ} (f : ℤ → ℂ) (cut : ∀ i, (D:ℤ) ≤ i → f i = 0)
    (m : ℤ) (hm : -2 ≤ m) (b : ℤ) :
    (∑ i ∈ range (D+2), cbinom ((b+1:ℤ):ℂ) i * f (m+i)) =
    (∑ i ∈ range (D+2), cbinom (b:ℂ) i * f (m+i)) +
    (∑ i ∈ range (D+2), cbinom (b:ℂ) i * f (m+1+i)) := by
  simp_rw [binomial_int,cbz_pascal_up,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n := D+1)
    (f := fun i => cbz b i * f (m+1+i))]
  simp only [Nat.cast_zero,zero_sub,cbz_apply_neg _ (show (-1:ℤ) < 0 by decide),zero_mul,
    cut (m+1+((D+1:ℕ):ℤ)) (by omega),mul_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_succ,add_sub_cancel_right,show m+(i+1:ℤ) = m+1+i by ring]

#print axioms correction_step
end MonsterRoute.Heat.Twining
end

/-! Two changes of coordinates on scalar Laurent coefficients.
The zero pole uses the binomial expansion. The double pole at
zero offset uses the ordinary cusp expansion. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

theorem shift_sum (D : ℕ) (f : ℤ → ℂ) :
    (∑ i ∈ Ico (-2:ℤ) (D:ℤ), f i) = ∑ r ∈ range (D+2), f (-2+r) := by
  symm
  refine sum_bij (fun r _ => -2+(r:ℤ)) ?_ ?_ ?_ (by intros; rfl)
  · intro r hr
    simp only [mem_range] at hr
    rw [mem_Ico]
    omega
  · intro a _ b _ eq
    omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨(i+2).toNat,mem_range.mpr (by omega),by omega⟩

theorem expand_square (D p : ℕ) (f : ℤ → ℂ) (c : ℕ → ℂ) :
    (∑ m ∈ range (width D), c m * squareRead D p f m) =
    ∑ i ∈ Ico (-2:ℤ) (D:ℤ), (∑ m ∈ range (width D), c m * sqBracketCoeffZ p m i) * f i := by
  simp only [squareRead,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem scalar_expansion {p : ℕ} (hp : 0 < p) (f : ℤ → ℂ)
    (cut : ∀ i, (D:ℤ) ≤ i → f i = 0) (a : ℂ) :
    circleRead D f 0 ((p:ℂ)-1+a) =
      ∑ m ∈ range (width D), (a^m/m.factorial) * squareRead D p f m := by
  rw [expand_square,circleRead]
  simp only [zero_add]
  rw [sum_range_succ,sum_range_succ,cut (D:ℤ) le_rfl,cut ((D+1:ℕ):ℤ) (by omega),
    mul_zero,add_zero,mul_zero,add_zero]
  let S := (range D).image (fun i : ℕ => (i:ℤ))
  have sub : S ⊆ Ico (-2:ℤ) (D:ℤ) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hr
    rw [mem_Ico]
    omega
  rw [← sum_subset sub (fun i hi out => ?_)]
  · unfold S
    rw [Finset.sum_image (by exact Int.ofNat_injective.injOn)]
    apply sum_congr rfl
    intro i hi
    rw [← shifted_binomial hp]
    simp only [sqBracketCoeffZ_natCast,sqCoeffZ,Int.toNat_natCast,Int.natCast_nonneg,↓reduceIte]
    congr 1
    rw [mem_range] at hi
    refine sum_subset (range_mono (by unfold width; omega)) ?_
    intro m _ h
    rw [sqBracketCoeff_eq_zero_of_lt _ (by simp at h; omega),mul_zero]
  have neg : i < 0 := by
    by_contra! h
    rw [mem_Ico] at hi
    exact out (mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩)
  rw [sum_eq_zero,zero_mul]
  intro m _
  rw [sqBracketCoeffZ_of_lt _ (by omega),mul_zero]

theorem scalar_base {p : ℕ} (hp : 0 < p) (D : ℕ) (f : ℤ → ℂ) :
    squareRead D p f (-2) + (∑ m ∈ range (width D), cusp m * squareRead D p f m) =
      circleRead D f (-2) p := by
  rw [expand_square,squareRead,← sum_add_distrib,shift_sum,circleRead]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  rw [← add_mul,show (-2:ℤ)+r = r-2 by omega]
  congr 1
  have t := sqBracketCoeffZ_neg_two_cusp hp r
  rw [finsum_eq_sum_of_support_subset _ (s := range D)] at t
  · have ev := even_terms (fun m => sqBracketCoeffZ p m ((r:ℤ)-2)) D
    simp only [smul_eq_mul,Nat.cast_zero] at ev
    rw [ev,cusp_zero,
      show (p:ℂ) = ((p:ℤ):ℂ) by simp,binomial_int]
    have e (i : ℕ) : cusp (2*i+2) = ((2*(i+2)-1:ℕ):ℂ) * zhuG (i+2) 0 := by
      rw [cusp,ite_eq_left (by omega),show (2*i+2)/2+1=i+2 by omega,
        show 2*(i+2)-1=2*i+2+1 by omega]
      push_cast
      rfl
    simp_rw [e,show ∀ i : ℕ, ((2*i+2:ℕ):ℤ) = 2*((i:ℤ)+2)-2 by intro i; omega]
    linear_combination t
  intro m hm
  by_contra bad
  have big := le_of_not_gt (mt mem_range.mpr bad)
  apply hm
  dsimp only
  rw [sqBracketCoeffZ_of_lt _ (by omega),mul_zero]

#print axioms scalar_expansion
#print axioms scalar_base
end MonsterRoute.Heat.Twining
end

/-! Subtracting the offset times the simple pole removes the
residue. Incrementing the offset now gives exactly a zero pole,
so finite differences recover the Bernoulli correction. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

variable (D p : ℕ) (f : ℤ → ℂ)

def centered (a : ℂ) :=
  circleRead D f (-2) (p+a) - a * circleRead D f (-1) ((p:ℂ)-1+a)

theorem centered_step (cut : ∀ i, (D:ℤ) ≤ i → f i = 0) (n : ℕ) :
    centered D p f ((n:ℂ)+1) = centered D p f n -
      (n:ℂ) * circleRead D f 0 ((p:ℂ)-1+n) := by
  have h (m : ℤ) (hm : -2 ≤ m) (b : ℤ) :
      circleRead D f m ((b:ℂ)+1) = circleRead D f m b + circleRead D f (m+1) b := by
    rw [← Int.cast_one (R := ℂ),← Int.cast_add]
    exact circle_step f cut m hm b
  have u := h (-2) le_rfl ((p:ℤ)+n)
  have v := h (-1) (by decide) ((p:ℤ)-1+n)
  push_cast at u v
  rw [show (p:ℂ)-1+n+1 = p+n by ring] at v
  unfold centered
  rw [← add_assoc,u,show (p:ℂ)-1+(n+1) = p+n by ring,v]
  ring

def circlePoly (m : ℤ) (b : ℂ) : Polynomial ℂ :=
  ∑ i ∈ range (D+2), binomialPoly b i * Polynomial.C (f (m+i))

theorem eval_circle (m : ℤ) (b a : ℂ) :
    (circlePoly D f m b).eval a = circleRead D f m (b+a) := by
  simp only [circlePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    binomial_eval,circleRead]

theorem centered_formula (hp : 0 < p) (cut : ∀ i, (D:ℤ) ≤ i → f i = 0) (a : ℂ) :
    centered D p f a = circleRead D f (-2) p -
      ∑ m ∈ range (width D), (correction m).eval a * squareRead D p f m := by
  let P := circlePoly D f (-2) p - Polynomial.X * circlePoly D f (-1) ((p:ℂ)-1)
  let Q := Polynomial.C (circleRead D f (-2) p) - ∑ m ∈ range (width D),
    correction m * Polynomial.C (squareRead D p f m)
  have left (x) : P.eval x = centered D p f x := by
    simp only [P,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,eval_circle,centered]
  have right (x) : Q.eval x = circleRead D f (-2) p -
      ∑ m ∈ range (width D), (correction m).eval x * squareRead D p f m := by
    simp only [Q,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_mul]
  suffices e : P = Q by rw [← left,← right,e]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n,rfl⟩
  change P.eval (n:ℂ) = Q.eval (n:ℂ)
  induction n with
  | zero => simp [left,right,centered,correction_zero]
  | succ n ih =>
    rw [left,right] at ih
    rw [Nat.cast_succ,left,right,centered_step D p f cut,ih,scalar_expansion hp f cut]
    simp_rw [correction_step,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    ring

#print axioms centered_formula
end MonsterRoute.Heat.Twining
end

/-! The remaining symmetry is a transformation of two explicit
Lambert series. It is independent of all vertex algebra data. -/
noncomputable section
namespace MonsterRoute.Heat.Twining
open Filter Topology Finset PowerSeries
open VOA VOA.VertexOperatorAlgebra Module MonsterRoute.Fractional
set_option maxHeartbeats 1100000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
open MonsterRoute.Products
variable {g : Aut V} {N D : ℕ}

open Offset

def shortValue (r : Fin N) {x : ℝ} (hx : 0 < x) (m : ℕ) :=
  if h : 0 < r.val then evaluate N (dual_pos hx) (simpleCoeff r h m) else 0

def coldCoeff (r : Fin N) {x : ℝ} (hx : 0 < x) (m : ℕ) :=
  cusp m - (correction m).eval ((r.val:ℂ)/N) +
    evaluate N (dual_pos hx) (coefficient r m) - ((r.val:ℂ)/N) * shortValue r hx m

/-- Exchange of the two periods, coefficient by coefficient.
At trivial phase the constant term drops out of every trace. -/
def LambertRotation (N : ℕ) : Prop :=
  ∀ (j : ℕ) (r : Fin N), ((r.val:ℤ)+j)%N = 0 →
    ∀ (x : ℝ) (hx : 0 < x) (m : ℕ), (0 < r.val ∨ 0 < m) →
      pull x (inserted r.pos j hx) m = coldCoeff r hx m

theorem centered_read {p : ℕ} (hp : 0 < p) (f : ℤ → ℂ)
    (cut : ∀ i, (D:ℤ) ≤ i → f i = 0) (r : Fin N) {x : ℝ} (hx : 0 < x) :
    doubleRead D p f r hx -
      (if live : 0 < r.val then ((r.val:ℂ)/N) * simpleRead D p f r live hx else 0) =
    squareRead D p f (-2) +
      ∑ m ∈ range (width D), coldCoeff r hx m * squareRead D p f m := by
  let a := (r.val:ℂ)/N
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have t : (((p:ℤ)*N+r.val:ℤ):ℂ)/N = p+a := by unfold a; push_cast; field_simp
  have u : ((((p:ℤ)-1)*N+r.val:ℤ):ℂ)/N = (p:ℂ)-1+a := by unfold a; push_cast; field_simp
  have z : (if live : 0 < r.val then ((r.val:ℂ)/N) * simpleRead D p f r live hx else 0) =
      a * (circleRead D f (-1) ((p:ℂ)-1+a) +
        ∑ m ∈ range (width D), shortValue r hx m * squareRead D p f m) := by
    by_cases h : 0 < r.val
    · simp only [dite_eq_left h,simpleRead,u,shortValue,a]
    have eq : r.val = 0 := by omega
    simp [h,show a = 0 by simp [a,eq]]
  have e := centered_formula D p f hp cut a
  rw [centered,← scalar_base hp] at e
  rw [z,doubleRead,t]
  simp only [coldCoeff,sub_mul,add_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  unfold a at *
  linear_combination e

theorem period_of_lambert (h : LambertRotation N) : PeriodIdentity N := by
  intro D p j hp _ r hr x hx f cut zero
  rw [centered_read hp f cut]
  congr 1
  apply sum_congr rfl
  intro m _
  by_cases t : 0 < r.val ∨ 0 < m
  · rw [h j r hr x hx m t]
  rw [show m = 0 by omega,Nat.cast_zero,zero (by omega),mul_zero,mul_zero]

theorem rotates_of_lambert (h : LambertRotation N) (s : Sample g N) (pos : 0 < N)
    (per : g^N = 1) (sr : StronglyRational V) (hol : Holomorphic V) : rotates g pos :=
  rotation_of_scalar (period_of_lambert h) s pos per sr hol

#print axioms rotates_of_lambert
#print LambertRotation
end MonsterRoute.Heat.Twining
end
