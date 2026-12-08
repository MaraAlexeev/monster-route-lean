import DescendantTranslation
import ExtremeDiagonal

/-! Choose the half-turn exp(πih). Its sign change between adjacent
weights makes the two translations and lowering compatible. All
formulas use bilinear maps on fixed grades with no cutoff parameters. -/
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


open Filter

def turn (h : ℂ) := Complex.exp (Real.pi * Complex.I * h)

theorem turn_ne (h) : turn h ≠ 0 := Complex.exp_ne_zero _

theorem turn_up (h) : turn (h+1) = -turn h := by
  simp [turn,mul_add,Complex.exp_add,Complex.exp_pi_mul_I]

theorem turn_down (h) : turn (h-1) = -turn h := by
  have e := turn_up (h-1)
  rw [sub_add_cancel] at e
  rw [e,neg_neg]

theorem raised (pos : 0 < n) (per : g^n = 1) {x h} (wx : x ∈ s.twist.weight h) :
    raise s x ∈ s.twist.weight (h+1) := by
  have t := Fractional.shifts s.twist pos (by rw [pow_right_comm,per,one_pow])
    V.conformal_mem wx 0
  unfold raise
  convert t using 2
  push_cast
  ring

theorem ordinary {y m} (my : y ∈ W.grading m) (l : ℤ) : W.L l y ∈ W.grading (m-l) := by
  have t := W.smul_mem_grading W.conformal_mem my (l+1)
  rwa [show 2+m-(l+1)-1 = m-l by omega] at t

variable (pos : 0 < n) (per : g^n = 1)

def vertical (W : VertexOperatorAlgebra B) (s : Sample (g^i) n) (pos : 0 < n) (per : g^n = 1)
    (T : Tensor s B) (m : ℤ) (h : ℂ) (k : ℤ) (d : ℕ) : B →ₗ[ℂ] s.carrier →ₗ[ℂ] A :=
  let e := packet_cut (W := W) (s := s) pos per m h
  turn h • coefficient W s T k e.choose e.choose_spec.choose d

include pos per in
theorem eventually_vertical (T : Tensor s B) (k : ℤ)
    {y m x h} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) :
    ∀ᶠ t : ℕ in atTop, Bounded t t (packet W s T k y x) ∧
      ∀ d, vertical W s pos per T m h k d y x =
        turn h • coefficient W s T k (t+1) (t+1) d y x := by
  let e := packet_cut (W := W) (s := s) pos per m h
  have cut := e.choose_spec.choose_spec.2.2 y my x wx T k
  filter_upwards [eventually_ge_atTop e.choose,eventually_ge_atTop e.choose_spec.choose] with t u v
  exact ⟨fun l j d h => cut l j d (h.imp (le_trans u) (le_trans v)),
    fun d => congrArg (fun a : A => turn h • a)
      (change_stable cut (by omega : e.choose ≤ t+1) (by omega : e.choose_spec.choose ≤ t+1)
        0 0 d).symm⟩

private theorem next_y (T : Tensor s B) (k : ℤ) (M d : ℕ) (y : B) (x : s.carrier) :
    changeAt M M (packet W s T k y x) 1 0 d =
      coefficient W s T (k+n) M M d (W.L 1 y) x := by
  rw [at_origin]
  simp only [changeAt,both,pow_zero,one_smul,zero_add]
  congr 1
  funext p
  congr 1
  funext q
  simp only [packet,add_comm 1 p,pow_succ,End.mul_apply]
  rw [show k+(((p+1:ℕ):ℤ)-q)*n = k+n+((p:ℤ)-q)*n by push_cast; ring]

private theorem next_x (T : Tensor s B) (k : ℤ) (M d : ℕ) (y : B) (x : s.carrier) :
    changeAt M M (packet W s T k y x) 0 1 d =
      -coefficient W s T (k-n) M M d y (lower s x) := by
  rw [at_origin]
  simp only [changeAt,both,pow_one,neg_one_smul,zero_add,neg_inj]
  congr 1
  funext p
  congr 1
  funext q
  simp only [packet,add_comm 1 q,pow_succ,End.mul_apply]
  rw [show k+((p:ℤ)-((q+1:ℕ):ℤ))*n = k-n+((p:ℤ)-q)*n by push_cast; ring]

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
local notation "C" => tensorAt data na ra



local notation "Y" => vertical W s pos per C
variable (pass : Passage s r P z b) {y : B} {x : s.carrier} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {m : ℤ} {h : ℂ} {k : ℤ} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h)
    (base : (k:ℂ)/n = h-m-1)
include pos per pass hy hx my wx base

theorem vertical_live (ny : y ≠ 0) (nx : x ≠ 0) :
    ∃ d, Y m h k d y x ≠ 0 := by
  obtain ⟨t,⟨_,eq⟩,ge⟩ := ((eventually_vertical pos per C k my wx).and
    (eventually_ge_atTop m.toNat)).exists
  obtain ⟨d,nd⟩ := all_pairs data pos pass.row na ra hy hx ny nx my wx base
    (show m.toNat < t+1 by omega) (Nat.succ_pos t)
  exact ⟨d,by rw [eq]; exact smul_ne_zero (turn_ne h) nd⟩

theorem vertical_grade (d : ℕ) : Y m h k d y x ∈ V.grading d ∧ Y m h k d y x ∈ part g a := by
  obtain ⟨t,_,eq⟩ := (eventually_vertical pos per C k my wx).exists
  have w := packet_law data pos pass.row na ra hy hx base
  rw [eq]
  exact ⟨Submodule.smul_mem _ _ (change_mem _ _ _ _ (fun _ _ => (w _ _ d).1)),
    Submodule.smul_mem _ _ (change_mem _ _ _ _ (fun _ _ => (w _ _ d).2.1))⟩

theorem vertical_lower (d : ℕ) :
    V.L 1 (Y m h k (d+1) y x) = ((m:ℂ)-h+d) • Y m h k d y x +
      Y (m-1) h (k+n) d (W.L 1 y) x + Y m (h-1) (k-n) d y (lower s x) := by
  have w : lower s x ∈ s.twist.weight (h-1) := by simpa using lower_grade pos per wx 1
  obtain ⟨t,⟨cut,eq⟩,⟨_,ey⟩,_,ex⟩ := ((eventually_vertical pos per C k my wx).and
    ((eventually_vertical pos per C (k+n) (ordinary my 1) wx).and
      (eventually_vertical pos per C (k-n) my w))).exists
  have big : Bounded (t+1) (t+1) (packet W s C k y x) :=
    fun l j d h => cut l j d (by omega)
  have law := packet_law data pos pass.row na ra hy hx base
  have e := change_ward big (V.L 1) ((m:ℂ)-h) (fun l j q => (law l j q).2.2) 0 0 d
  simp only [Nat.cast_zero,sub_zero,add_zero,zero_add,next_y,next_x] at e
  rw [eq,eq,ey,ex,turn_down,map_smul]
  change turn h • V.L 1 (changeAt (t+1) (t+1) (packet W s C k y x) 0 0 (d+1)) = _
  rw [e]
  change turn h • (((m:ℂ)-h+d) • coefficient W s C k (t+1) (t+1) d y x + _ + _) = _
  module

variable (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
include inv rad

theorem vertical_dy (d : ℕ) :
    Y (m+1) h (k-n) d (W.L (-1) y) x = ((d:ℂ)-m-h) • Y m h k d y x := by
  have w : W.L (-1) y ∈ W.grading (m+1) := by simpa using ordinary my (-1)
  obtain ⟨t,⟨cut,eq⟩,_,ey⟩ := ((eventually_vertical pos per C k my wx).and
    (eventually_vertical pos per C (k-n) w wx)).exists
  rw [ey,eq,derivative_y data na ra pos per inv rad pass hy hx base my cut,smul_comm]

theorem vertical_dx (d : ℕ) :
    Y m (h+1) (k+n) d y (raise s x) =
      V.L (-1) (previous (fun q => Y m h k q y x) d) - ((d:ℂ)-m-h) • Y m h k d y x := by
  obtain ⟨t,⟨cut,eq⟩,_,ex⟩ := ((eventually_vertical pos per C k my wx).and
    (eventually_vertical pos per C (k+n) my (raised pos per wx))).exists
  have prev : previous (fun q => Y m h k q y x) d =
      turn h • previous (fun q => coefficient W s C k (t+1) (t+1) q y x) d := by
    cases d <;> simp [previous,eq]
  rw [ex,eq,prev,turn_up,map_smul,derivative_x data na ra pos per inv rad pass hy hx base wx cut]
  module

#print axioms vertical_live
#print axioms vertical_grade
#print axioms vertical_lower
#print axioms vertical_dy
#print axioms vertical_dx
end MonsterRoute.PowerSectors.Desc
end
