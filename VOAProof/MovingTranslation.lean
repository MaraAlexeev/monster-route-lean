import DescendantSeries
import InsertionModes
import VOA.Core.InvariantFormFHL2

/-! Exact translations before summing the two input exponentials. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}

def previous (f : ℕ → A) : ℕ → A
  | 0 => 0
  | d+1 => f d

omit [Module ℂ A] in
theorem prev_eq (f : ℕ → A) (d) : previous f d = if d = 0 then 0 else f (d-1) := by
  cases d <;> simp [previous]

private theorem div_shift (j : ℕ) (x : A) :
    ((j+1:ℕ):ℂ) • divided V (j+1) x = V.L (-1) (divided V j x) := by
  simp only [divided,LinearMap.smul_apply,pow_succ',End.mul_apply,map_smul,smul_smul,
    Nat.factorial_succ,Nat.cast_mul]
  rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero j),mul_one]

private theorem div_comm (j : ℕ) (x : A) :
    divided V j (V.L (-1) x) = V.L (-1) (divided V j x) := by
  simp only [divided,LinearMap.smul_apply,map_smul,← End.mul_apply,← pow_succ,← pow_succ']

theorem translate_moment (V : VertexOperatorAlgebra A) (f : ℤ → A) (d : ℕ) :
    (∑ j ∈ range (d+1), (j:ℂ) • divided V j (f ((d:ℤ)-j))) =
      V.L (-1) (previous (translatedSeries V f) d) := by
  cases d with
  | zero => simp [previous]
  | succ d =>
    rw [sum_range_succ',previous,translatedSeries,map_sum]
    simp only [Nat.cast_zero,zero_smul,add_zero]
    apply sum_congr rfl
    intro j _
    rw [div_shift,show ((d+1:ℕ):ℤ)-((j+1:ℕ):ℤ) = (d:ℤ)-j by omega]

theorem translate_previous (V : VertexOperatorAlgebra A) (f : ℤ → A) (z : f (-1) = 0) (d : ℕ) :
    translatedSeries V (fun q => V.L (-1) (f (q-1))) d =
      V.L (-1) (previous (translatedSeries V f) d) := by
  cases d with
  | zero => simp [translatedSeries,previous,z]
  | succ d =>
    rw [translatedSeries,sum_range_succ,previous,translatedSeries,map_sum]
    simp only [sub_self,zero_sub,z,map_zero,add_zero]
    apply sum_congr rfl
    intro j _
    rw [div_comm,show ((d+1:ℕ):ℤ)-j-1 = (d:ℤ)-j by omega]

theorem translate_linear (V : VertexOperatorAlgebra A) (u v f : ℤ → A)
    (a : ℂ) (d : ℕ) (eq : ∀ t : ℤ, u t = v t + (a+t) • f t) :
    translatedSeries V u d = translatedSeries V v d + (a+d) • translatedSeries V f d -
      V.L (-1) (previous (translatedSeries V f) d) := by
  rw [← translate_moment]
  unfold translatedSeries
  rw [smul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [eq,map_add,map_smul]
  push_cast
  module

def raise (s : Sample (g^i) n) := s.twist.YM V.conformalVector 0

private theorem ladder {M : Type} [AddCommGroup M] [Module ℂ M]
    (D L : End ℂ M) (h : ℂ) (x : M)
    (comm : ∀ j : ℕ, L (D ((L^j) x)) - D (L ((L^j) x)) = (2*(h-j)) • (L^j) x)
    (j : ℕ) :
    (L^(j+1)) (D x) = D ((L^(j+1)) x) + (((j+1:ℕ):ℂ)*(2*h-j)) • (L^j) x := by
  induction j with
  | zero => simpa using sub_eq_iff_eq_add'.mp (comm 0)
  | succ j ih =>
    have e := comm (j+1)
    rw [pow_succ' _ (j+1),End.mul_apply,End.mul_apply,ih,map_add,map_smul,
      ← End.mul_apply L (L^j),← pow_succ']
    push_cast at e ⊢
    linear_combination (norm := module) e

theorem ordinary_ladder {y m} (my : y ∈ W.grading m) (j : ℕ) :
    (W.L 1^(j+1)) (W.L (-1) y) = W.L (-1) ((W.L 1^(j+1)) y) +
      (((j+1:ℕ):ℂ)*(2*m-j)) • (W.L 1^j) y := by
  apply ladder
  intro p
  rw [L1_Lneg1_grading W (W.L_one_pow_mem my p),add_sub_cancel_left]
  push_cast
  rfl

theorem twist_ladder (pos : 0 < n) (per : g^n = 1) {x h} (wx : x ∈ s.twist.weight h) (j : ℕ) :
    (lower s^(j+1)) (raise s x) = raise s ((lower s^(j+1)) x) +
      (((j+1:ℕ):ℂ)*(2*h-j)) • (lower s^j) x := by
  apply ladder
  intro p
  have t := plus_comm pos per V.conformal_mem (n:ℤ) ((lower s^p) x)
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [sub_self,L1_conformal_zero,map_zero,Pi.zero_apply,LinearMap.zero_apply,zero_add,
    Int.cast_natCast,div_self nn,s.twist.L0_weight _ _ (lower_grade pos per wx p),smul_smul] at t
  norm_num at t
  exact t

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
local notation "C" => tensorAt data na ra
local notation "R" => Passage s r P z b

/-- Translate the horizontal test coefficients at all output weights. -/
def series (V : VertexOperatorAlgebra A) {M : Type} [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (T : ℤ → ℤ → B →ₗ[ℂ] M →ₗ[ℂ] A) (k : ℤ) (y : B) (x : M) :=
  translatedSeries V (fun d => T (k+d*n) d y x)

local notation "S" => series V n C

theorem input_x (pos : 0 < n) (per : g^n = 1)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pass : R) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k : ℤ) (d : ℕ) :
    S (k+n) y (raise s x) d =
      S (k+n) (W.L 1 y) x d + ((k:ℂ)/n+1+d) • S k y x d -
      V.L (-1) (previous (S k y x) d) := by
  apply translate_linear
  intro t
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [raise,raw_minus data na ra pos per inv rad pass hy hx,show k+n+t*n-n = k+t*n by ring]
  push_cast
  rw [add_div,add_div,div_self nn,mul_div_cancel_right₀ _ nn]

theorem input_y (pos : 0 < n) (per : g^n = 1)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pass : R) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k : ℤ) (d : ℕ) :
    S (k-n) (W.L (-1) y) x d =
      S (k-n) y (lower s x) d + (-((k:ℂ)/n)-1+d) • S k y x d := by
  let f := fun t : ℤ => C (k+t*n) t y x
  let u := fun t : ℤ => C (k-n+t*n) t (W.L (-1) y) x
  let v := fun t : ℤ => C (k-n+t*n) t y (lower s x)
  have z : f (-1) = 0 := by
    have a' := (tensor_spec data na ra hy hx (k+(-1:ℤ)*n) (-1)).1
    rwa [V.positivity _ (by decide),Submodule.mem_bot] at a'
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have law (t : ℤ) : u t = (v t + V.L (-1) (f (t-1))) + (-((k:ℂ)/n)-1+t) • f t := by
    unfold u v f lower
    rw [show k-n+t*n = k+t*n-n by ring,raw_plus data na ra pos per inv rad pass hy hx,
      show k+t*n-n = k+(t-1)*n by ring]
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ nn]
    congr 2
    ring
  have eq := translate_linear V u (fun t => v t + V.L (-1) (f (t-1))) f _ d law
  have sum : translatedSeries V (fun t => v t + V.L (-1) (f (t-1))) d =
      translatedSeries V v d + translatedSeries V (fun t => V.L (-1) (f (t-1))) d := by
    simp only [translatedSeries,map_add,sum_add_distrib]
  rw [sum,translate_previous V f z] at eq
  change translatedSeries V u d = translatedSeries V v d + _ • translatedSeries V f d
  rw [eq]
  abel

#print axioms twist_ladder
#print axioms input_x
#print axioms input_y
end MonsterRoute.PowerSectors.Desc
end
