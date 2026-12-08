import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exchanging sums at weight two. Take a difference along
the direction with a nontrivial phase. Its cubic decay permits
Fubini, and summing the difference recovers the desired sums. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

def kernel (k : ℕ) (z : ℍ) (a b : ℤ) : ℂ := 1 / ((a:ℂ)*z+b)^k

theorem absolute {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    Summable (fun p : ℤ × ℤ => kernel k z p.1 p.2) := by
  simpa [kernel,EisensteinSeries.eisSummand,zpow_neg] using summable_prod_eisSummand hk z

private theorem mixed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b^2+a^2*b ≤ 2*(a^3+b^3) := by
  have h := mul_nonneg (sq_nonneg (a-b)) (add_nonneg ha hb)
  nlinarith [pow_nonneg ha 3,pow_nonneg hb 3]

theorem gain (u v : ℂ) :
    ‖1/u^2 - 1/v^2‖ ≤ 2*‖v-u‖*(‖1/u^3‖+‖1/v^3‖) := by
  simp only [one_div,norm_inv,norm_pow]
  by_cases a : u = 0
  · subst u
    by_cases b : v = 0
    · simp [b]
    simp only [zero_pow (by decide : 2 ≠ 0),inv_zero,zero_sub,norm_neg,norm_inv,norm_pow,
      sub_zero,norm_zero,zero_pow (by decide : 3 ≠ 0),zero_add]
    have h := norm_pos_iff.mpr b
    field_simp
    linarith
  by_cases b : v = 0
  · subst v
    simp only [zero_pow (by decide : 2 ≠ 0),inv_zero,sub_zero,norm_inv,norm_pow,
      zero_sub,norm_neg,norm_zero,zero_pow (by decide : 3 ≠ 0),add_zero]
    have h := norm_pos_iff.mpr a
    field_simp
    linarith
  rw [show (u^2)⁻¹-(v^2)⁻¹ = (v-u)*(u⁻¹*v⁻¹^2+u⁻¹^2*v⁻¹) by field_simp; ring,norm_mul]
  have t := norm_add_le (u⁻¹*v⁻¹^2) (u⁻¹^2*v⁻¹)
  simp only [norm_mul,norm_inv,norm_pow] at t
  simp only [← inv_pow]
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.trans (mixed (by positivity) (by positivity))) (norm_nonneg _)

def step : (ℤ × ℤ) ≃ (ℤ × ℤ) := (Equiv.addRight (1:ℤ)).prodCongr (Equiv.refl ℤ)

theorem difference (z : ℍ) :
    Summable (fun p : ℤ × ℤ => kernel 2 z p.1 p.2 - kernel 2 z (p.1+1) p.2) := by
  have h := (absolute (k := 3) (by decide) z).norm
  have t := (h.add (step.summable_iff.mpr h)).mul_left (2*‖(z:ℂ)‖)
  apply Summable.of_norm_bounded t
  rintro ⟨a,b⟩
  have e := gain ((a:ℂ)*z+b) (((a+1:ℤ):ℂ)*z+b)
  rw [show (((a+1:ℤ):ℂ)*z+b)-((a:ℂ)*z+b) = z by push_cast; ring] at e
  exact e

theorem commute {f : ℤ → ℤ → ℂ} (h : Summable (fun p : ℤ × ℤ => f p.1 p.2)) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have t := h.prod_symm
  exact h.tsum_prod.symm.trans (((Equiv.prodComm ℤ ℤ).tsum_eq _).symm.trans t.tsum_prod)

theorem cancel_step (c : ℂ) (ne : c ≠ 1) (f : ℤ → ℤ → ℂ)
    (row : ∀ a, Summable (f a)) (col : ∀ b, Summable (fun a => f a b))
    (outer : Summable (fun a => ∑' b, f a b))
    (diff : Summable (fun p : ℤ × ℤ => f p.1 p.2 - c*f (p.1+1) p.2)) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have telescope (u : ℤ → ℂ) (h : Summable u) :
      (∑' a, (u a - c*u (a+1))) = (1-c)*(∑' a, u a) := by
    have t : Summable (fun a => u (a+1)) := (Equiv.addRight (1:ℤ)).summable_iff.mpr h
    rw [h.tsum_sub (t.mul_left c),tsum_mul_left,
      show (∑' a, u (a+1)) = ∑' a, u a from (Equiv.addRight (1:ℤ)).tsum_eq u]
    ring
  have d := commute (f := fun a b => f a b - c*f (a+1) b) diff
  have h (a : ℤ) := (row a).tsum_sub ((row (a+1)).mul_left c)
  simp only [h,tsum_mul_left] at d
  rw [telescope _ outer] at d
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne.symm)
  rw [d,← tsum_mul_left]
  exact tsum_congr (fun b => telescope _ (col b))

#print axioms difference
#print axioms cancel_step
end MonsterRoute.Heat.Periods
end

/-! Reordering the character-weighted lattice sum. For a
nontrivial phase the translated sum differs by a known scalar.
At higher weights ordinary absolute convergence suffices. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

def phased (k : ℕ) (z : ℍ) (a : ℂ) (n b : ℤ) := a^n * kernel k z n b

theorem phased_sum {ι : Type} {f : ι → ℂ} (h : Summable f) (j : ι → ℤ)
    {a : ℂ} (unit : ‖a‖ = 1) : Summable (fun i => a^(j i) * f i) := by
  exact Summable.of_norm_bounded h.norm (fun i => by rw [norm_mul,norm_zpow,unit,one_zpow,one_mul])

theorem swap {k : ℕ} (hk : 2 ≤ k) (z : ℍ) {a : ℂ} (unit : ‖a‖ = 1)
    (ok : a ≠ 1 ∨ 3 ≤ k)
    (row : ∀ n, Summable (phased k z a n))
    (col : ∀ b, Summable (fun n => phased k z a n b))
    (outer : Summable (fun n => ∑' b, phased k z a n b)) :
    (∑' n, ∑' b, phased k z a n b) = ∑' b, ∑' n, phased k z a n b := by
  by_cases high : 3 ≤ k
  · exact commute (phased_sum (absolute high z) Prod.fst unit)
  have ne := ok.resolve_right high
  have nz : a ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have eq : k = 2 := by omega
  subst k
  apply cancel_step a⁻¹ (by simpa using ne) _ row col outer
  refine (phased_sum (difference z) Prod.fst unit).congr ?_
  rintro ⟨n,b⟩
  simp only [phased,zpow_add₀ nz,zpow_one]
  field_simp

#print axioms swap
end MonsterRoute.Heat.Periods
end

/-! Split a sum into progressions and select one progression
by the finite Fourier transform. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

variable {N : ℕ} [NeZero N] {ζ : ℂ}

theorem split_int {f : ℤ → ℂ} (h : Summable f) :
    (∑' n, f n) = ∑ j : Fin N, ∑' b : ℤ, f (b*N+j.val) := by
  let e := (Equiv.prodComm (Fin N) ℤ).trans (Int.divModEquiv N).symm
  refine (e.tsum_eq f).symm.trans ((e.summable_iff.mpr h).tsum_prod.trans ?_)
  rw [tsum_fintype]
  rfl

theorem split_nat {f : ℕ → ℂ} (h : Summable f) :
    (∑' n, f n) = ∑ j : Fin N, ∑' b : ℕ, f (b*N+j.val) := by
  let e := (Equiv.prodComm (Fin N) ℕ).trans (Nat.divModEquiv N).symm
  refine (e.tsum_eq f).symm.trans ((e.summable_iff.mpr h).tsum_prod.trans ?_)
  rw [tsum_fintype]
  rfl

theorem orthogonal (pr : IsPrimitiveRoot ζ N) (r j : Fin N) :
    (∑ i : Fin N, (ζ^r.val)⁻¹ ^ i.val * (ζ^j.val)^i.val) =
      if j = r then (N:ℂ) else 0 := by
  have nz := pow_ne_zero r.val (pr.ne_zero (NeZero.ne N))
  simp_rw [← mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((ζ^r.val)⁻¹ * ζ^j.val)^i)]
  split
  · rename_i e
    simp [e,nz]
  rename_i ne
  have t : (ζ^r.val)⁻¹ * ζ^j.val ≠ 1 := by
    rw [mul_comm,← div_eq_mul_inv,Ne,div_eq_one_iff_eq nz]
    exact fun h => ne (Fin.ext (pr.pow_inj j.isLt r.isLt h))
  rw [geom_sum_eq t,mul_pow,inv_pow,pow_right_comm ζ r.val,pow_right_comm ζ j.val,
    pr.pow_eq_one,one_pow,one_pow,inv_one,mul_one,sub_self,zero_div]

theorem select (pr : IsPrimitiveRoot ζ N) (r : Fin N) {f : ℕ → ℂ}
    (all : ∀ i : Fin N, Summable (fun n => (ζ^n)^i.val*f n)) :
    (∑ i : Fin N, (ζ^r.val)⁻¹ ^ i.val * ∑' n, (ζ^n)^i.val * f n) =
      N * ∑' b : ℕ, f (b*N+r.val) := by
  simp_rw [fun i => split_nat (N := N) (all i),pow_add,show ∀ b : ℕ, ζ^(b*N) = (ζ^N)^b by intro b; rw [mul_comm,pow_mul],pr.pow_eq_one,one_pow,one_mul,tsum_mul_left,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,orthogonal pr r,ite_mul,zero_mul]
  simp

#print axioms select
end MonsterRoute.Heat.Periods
end

/-! A phase along an integer translate selects a fractional
progression in the Fourier expansion. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

open Complex
variable {N : ℕ} [NeZero N]

def unity (N : ℕ) := exp (2*π*I/N)

theorem primitive : IsPrimitiveRoot (unity N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)

def divide (z : ℍ) (j : Fin N) : ℍ :=
  ⟨((z:ℂ)+j.val)/N,by
    have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by simp,Complex.div_ofReal_im]
    simpa using div_pos z.im_pos hn⟩

def termAt (k : ℕ) (z : ℍ) (a : ℂ) := a^k * exp (2*π*I*z*a)
def factor (k : ℕ) := (-2*π*I)^(k+1)/(k.factorial:ℂ)

theorem translated (k : ℕ) (z : ℍ) (j : Fin N) (n : ℕ) :
    (n:ℂ)^k * exp (2*π*I*(divide z j:ℂ))^n =
      (unity N ^ n)^j.val * ((n:ℂ)^k * exp (2*π*I*z*(n/N))) := by
  rw [unity,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    mul_left_comm _ ((n:ℂ)^k),← Complex.exp_add]
  change (n:ℂ)^k * exp ((n:ℂ)*(2*π*I*(((z:ℂ)+j.val)/N))) = _
  congr 2
  ring

theorem series_split (k : ℕ) (z : ℍ) (r : Fin N) :
    (∑ j : Fin N, (unity N ^ r.val)⁻¹ ^ j.val *
      ∑' n : ℕ, (n:ℂ)^k * exp (2*π*I*(divide z j:ℂ))^n) =
      (N:ℂ)^(k+1) * ∑' b : ℕ, termAt k z ((b:ℂ)+r.val/N) := by
  let f (n : ℕ) := (n:ℂ)^k * exp (2*π*I*z*(n/N))
  have h (j : Fin N) : Summable (fun n => (unity N ^ n)^j.val * f n) := by
    have t : Summable (fun n : ℕ => (n:ℂ)^k * exp (2*π*I*(divide z j:ℂ))^n) := by
      simpa using summable_pow_mul_cexp k 1 (divide z j)
    exact t.congr (translated k z j)
  simp_rw [translated]
  rw [select primitive r h,pow_succ',mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro b
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : ((b*N+r.val:ℕ):ℂ) = N*((b:ℂ)+r.val/N) := by push_cast; field_simp
  unfold f termAt
  rw [e,mul_pow,mul_div_cancel_left₀ _ nz,mul_assoc]

theorem phase_lipschitz {k : ℕ} (hk : 1 ≤ k) (z : ℍ) (r : Fin N) :
    (∑' b : ℤ, ((unity N ^ r.val)⁻¹)^b * (1/((z:ℂ)+b)^(k+1))) =
      factor k * ∑' n : ℕ, termAt k z ((n:ℂ)+r.val/N) := by
  let a := (unity N ^ r.val)⁻¹
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have unit : ‖a‖ = 1 := by
    unfold a
    rw [norm_inv,norm_pow,primitive.norm'_eq_one (NeZero.ne N),one_pow,inv_one]
  have an : a ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have per : a ^ N = 1 := by
    unfold a
    rw [inv_pow,pow_right_comm,primitive.pow_eq_one,one_pow,inv_one]
  have h : Summable (fun b : ℤ => 1/((z:ℂ)+b)^(k+1)) := by
    simpa only [Int.cast_one,one_mul,zpow_natCast,one_div] using
      EisensteinSeries.linear_right_summable z 1 (k := ((k+1:ℕ):ℤ)) (by omega)
  rw [split_int (N := N) (phased_sum h (fun b => b) unit)]
  have e (j : Fin N) (b : ℤ) :
      a^(b*N+(j.val:ℤ)) * (1/((z:ℂ)+((b*N+(j.val:ℤ):ℤ):ℂ))^(k+1)) =
      (((N:ℂ)^(k+1))⁻¹ * a^j.val) * (1/((divide z j:ℂ)+b)^(k+1)) := by
    rw [zpow_add₀ an,mul_comm b,zpow_mul,zpow_natCast,per,one_zpow,one_mul,zpow_natCast]
    have q : (z:ℂ)+((b*N+(j.val:ℤ):ℤ):ℂ) = (N:ℂ)*((divide z j:ℂ)+b) := by
      change _ = (N:ℂ)*((((z:ℂ)+j.val)/N)+b)
      push_cast
      field_simp
      ring
    rw [mul_comm (N:ℤ) b,q,mul_pow]
    field_simp
  simp_rw [e,tsum_mul_left,EisensteinSeries.qExpansion_identity hk]
  have t := congrArg (fun b => ((N:ℂ)^(k+1))⁻¹ * (factor k * b)) (series_split k z r)
  rw [mul_left_comm _ (factor k) ((N:ℂ)^(k+1) * _),inv_mul_cancel_left₀ (pow_ne_zero _ nz)] at t
  rw [← t,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  unfold factor a
  ring

#print axioms phase_lipschitz
end MonsterRoute.Heat.Periods
end

/-! Exchange the periods of a rectangular lattice. The character
moves from one integer coordinate to the other. -/
noncomputable section
namespace MonsterRoute.Heat.Periods
open Filter Topology Finset
open scoped Real UpperHalfPlane
set_option maxHeartbeats 1200000

def line (k : ℕ) (a z : ℂ) := ∑' b : ℤ, a^b * (1/(z+b)^k)

theorem minus_line (k : ℕ) (a z : ℂ) :
    line k a (-z) = (-1:ℂ)^k * line k a⁻¹ z := by
  unfold line
  rw [← (Equiv.neg ℤ).tsum_eq (fun b => a^b * (1/(-z+b)^k)),← tsum_mul_left]
  apply tsum_congr
  intro b
  simp only [Equiv.neg_apply,Int.cast_neg,zpow_neg,inv_zpow,
    show -z + -(b:ℂ) = (-1:ℂ)*(z+b) by ring,mul_pow,one_div,mul_inv,← inv_pow,inv_neg,inv_one]
  ring

theorem exchange {k : ℕ} (hk : 2 ≤ k) (z w : ℍ) (inv : (z:ℂ)*w = -1)
    {a : ℂ} (unit : ‖a‖ = 1) (ok : a ≠ 1 ∨ 3 ≤ k)
    (hot : Summable (fun n : ℤ => a^n * line k 1 (n*z))) :
    (z:ℂ)^k * (∑' n : ℤ, a^n * line k 1 (n*z)) =
      ∑' n : ℤ, line k a (n*w) := by
  have eq (n : ℤ) : a^n * line k 1 (n*z) = ∑' b, phased k z a n b := by
    simp only [line,one_zpow,one_mul,phased,kernel,tsum_mul_left]
  have row (n : ℤ) : Summable (phased k z a n) := by
    change Summable (fun b => phased k z a n b)
    simpa only [phased,kernel,one_div,zpow_natCast] using
      (EisensteinSeries.linear_right_summable z n (k := (k:ℤ)) (by omega)).mul_left (a^n)
  have col (b : ℤ) : Summable (fun n => phased k z a n b) := by
    simpa only [phased,kernel,one_div,zpow_natCast] using phased_sum
      (EisensteinSeries.linear_left_summable (UpperHalfPlane.ne_zero z) b
        (k := (k:ℤ)) (by omega)) (fun n => n) unit
  simp_rw [eq] at hot ⊢
  rw [swap hk z unit ok row col hot,← tsum_mul_left,
    ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => line k a (n*w))]
  apply tsum_congr
  intro b
  rw [← tsum_mul_left,line]
  apply tsum_congr
  intro n
  have e : (n:ℂ)*z+b = z * (((Equiv.neg ℤ b:ℤ):ℂ)*w+n) := by
    simp only [Equiv.neg_apply,Int.cast_neg]
    linear_combination (b:ℂ)*inv
  rw [phased,kernel,e,mul_pow,one_div,mul_inv,one_div,mul_left_comm,
    ← mul_assoc ((z:ℂ)^k),mul_inv_cancel₀ (pow_ne_zero _ (UpperHalfPlane.ne_zero z)),one_mul]

#print axioms exchange
end MonsterRoute.Heat.Periods
end
