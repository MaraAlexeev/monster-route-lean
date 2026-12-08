import MovingTranslation
import ShiftSummation

/-! Translation on the two arguments after changing both local coordinates. -/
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


theorem series_left (T : Tensor s B) (k : ℤ) (y v : B) (x : s.carrier) (c : ℂ) (d : ℕ) :
    series V n T k (y+c • v) x d =
      series V n T k y x d + c • series V n T k v x d := by
  simp [series,translatedSeries,smul_sum,sum_add_distrib]

theorem series_right (T : Tensor s B) (k : ℤ) (y : B) (x v : s.carrier) (c : ℂ) (d : ℕ) :
    series V n T k y (x+c • v) d =
      series V n T k y x d + c • series V n T k y v d := by
  simp [series,translatedSeries,smul_sum,sum_add_distrib]

theorem packet_series (T : Tensor s B) (k : ℤ) (y : B) (x : s.carrier) (l j d : ℕ) :
    packet W s T k y x l j d =
      series V n T (k+((l:ℤ)-j)*n) ((W.L 1 ^ l) y) ((lower s ^ j) x) d := rfl

theorem at_origin (T : Tensor s B) (k M N d) (y : B) (x : s.carrier) :
    coefficient W s T k M N d y x =
      both M N (fun l j => packet W s T k y x l j d) := by
  simp [coefficient,changeAt,both]

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
local notation "C" => tensorAt data na ra



local notation "S" => series V n C
variable (pos : 0 < n) (per : g^n = 1)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
    (pass : Passage s r P z b) {y : B} {x : s.carrier} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {m : ℤ} {h : ℂ} {k : ℤ} (base : (k:ℂ)/n = h-m-1)
include pos per inv rad pass hy hx base
local notation "f" => packet W s C k y x

private theorem along_y (l j d : ℕ) :
    S (k-n+((l:ℤ)-j)*n) (W.L (-1) ((W.L 1 ^ l) y)) ((lower s ^ j) x) d =
      f l (j+1) d + ((d:ℂ)+m-h-l+j) • f l j d := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show k-n+((l:ℤ)-j)*n = k+((l:ℤ)-j)*n-n by ring,
    input_y data na ra pos per inv rad pass (L_phase 1 hy l) (lower_phase pass.row hx j)]
  rw [packet_series C k y x l (j+1) d]
  rw [pow_succ',End.mul_apply,show k+((l:ℤ)-((j+1:ℕ):ℤ))*n = k+((l:ℤ)-j)*n-n by push_cast; ring]
  rw [show -(((k+((l:ℤ)-j)*n:ℤ):ℂ)/n)-1+d = (d:ℂ)+m-h-l+j by
    push_cast; rw [add_div,base,mul_div_cancel_right₀ _ nn]; ring]
  rfl

private theorem along_x (l j d : ℕ) :
    S (k+n+((l:ℤ)-j)*n) ((W.L 1 ^ l) y) (raise s ((lower s ^ j) x)) d =
      f (l+1) j d + ((d:ℂ)+h-m-j+l) • f l j d - V.L (-1) (previous (f l j) d) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [show k+n+((l:ℤ)-j)*n = k+((l:ℤ)-j)*n+n by ring,
    input_x data na ra pos per inv rad pass (L_phase 1 hy l) (lower_phase pass.row hx j)]
  rw [packet_series C k y x (l+1) j d]
  rw [pow_succ',End.mul_apply,show k+((((l+1:ℕ):ℤ))-j)*n = k+((l:ℤ)-j)*n+n by push_cast; ring]
  rw [show (((k+((l:ℤ)-j)*n:ℤ):ℂ)/n)+1+d = (d:ℂ)+h-m-j+l by
    push_cast; rw [add_div,base,mul_div_cancel_right₀ _ nn]; ring]
  rfl

theorem derivative_y (my : y ∈ W.grading m) {M N} (cut : Bounded M N f) (d : ℕ) :
    coefficient W s C (k-n) (M+1) (N+1) d (W.L (-1) y) x =
      ((d:ℂ)-m-h) • coefficient W s C k (M+1) (N+1) d y x := by
  rw [at_origin,at_origin,show (d:ℂ)-m-h = d+m-h-2*m by ring]
  refine collapse M (N+1) (fun l j => f l j d) (fun l j => packet W s C (k-n) (W.L (-1) y) x l j d) ((d:ℂ)+m-h) (2*m)
    (fun j => cut _ _ _ (.inl le_rfl)) (fun l => cut _ _ _ (.inr (by omega))) ?_ ?_
  · intro j
    simpa only [packet,series,pow_zero,End.one_apply,Nat.cast_zero,sub_zero] using
      along_y data na ra pos per inv rad pass hy hx base 0 j d
  · intro l j
    change S (k-n+(((l+1:ℕ):ℤ)-j)*n) ((W.L 1 ^ (l+1)) (W.L (-1) y)) ((lower s ^ j) x) d = _
    rw [ordinary_ladder my,series_left (s := s),along_y data na ra pos per inv rad pass hy hx base,
      show k-n+(((l+1:ℕ):ℤ)-j)*n = k+((l:ℤ)-j)*n by push_cast; ring]
    rfl

theorem derivative_x (wx : x ∈ s.twist.weight h) {M N} (cut : Bounded M N f) (d : ℕ) :
    coefficient W s C (k+n) (M+1) (N+1) d y (raise s x) =
      ((d:ℂ)-m-h) • coefficient W s C k (M+1) (N+1) d y x -
      V.L (-1) (previous (fun q => coefficient W s C k (M+1) (N+1) q y x) d) := by
  have prev :
      previous (fun q => coefficient W s C k (M+1) (N+1) q y x) d =
        both (M+1) (N+1) (fun l j => previous (f l j) d) := by
    cases d with
    | zero => simp [previous,both,apply_fold]
    | succ d => exact at_origin C k _ _ d y x
  rw [prev,at_origin,at_origin,show (d:ℂ)-m-h = d+h-m-2*h by ring]
  refine collapse_other (M+1) N (fun l j => f l j d) (fun l j => packet W s C (k+n) y (raise s x) l j d) (fun l j => previous (f l j) d) ((d:ℂ)+h-m) (2*h)
    (V.L (-1)) (fun l => cut _ _ _ (.inr le_rfl)) (fun j => cut _ _ _ (.inl (by omega))) ?_ ?_
  · intro l
    simpa only [packet,series,pow_zero,End.one_apply,Nat.cast_zero,sub_zero] using
      along_x data na ra pos per inv rad pass hy hx base l 0 d
  · intro l j
    change S (k+n+((l:ℤ)-((j+1:ℕ):ℤ))*n) ((W.L 1 ^ l) y) ((lower s ^ (j+1)) (raise s x)) d = _
    rw [twist_ladder pos per wx,series_right (s := s),along_x data na ra pos per inv rad pass hy hx base,
      show k+n+((l:ℤ)-((j+1:ℕ):ℤ))*n = k+((l:ℤ)-j)*n by push_cast; ring]
    rfl

#print axioms derivative_y
#print axioms derivative_x
end MonsterRoute.PowerSectors.Desc
end
