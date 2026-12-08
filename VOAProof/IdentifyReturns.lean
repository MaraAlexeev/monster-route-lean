import FiniteReturnTest
import ReturnWeights
import SectorReturns

/-! The explicit descendant formula is the restriction of a single
ordinary intertwining operator over the fixed algebra. All pairs of
opposite branches give the same answer on these sectors. -/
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


open VOA.LogTensor VOA.Huang.LiRegular
variable {e : ExtendsFixed g W}
variable (pos : 0 < n) (per : g^n = 1)
    (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule)
    (p : ℤ)
local notation "Z" => genuine pos per iv rd iq rq H p (-p-1)
local notation "Y" => firstSwap pos per H p

variable (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (pass : Passage s r P z b)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    {y : B} {x : s.carrier} {m : ℤ} {h : ℂ} {k : ℤ}
    (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h) (base : (k:ℂ)/n = h-m-1)
local notation "C" => tensorAt data na ra
include pass eq hy hx wx

open Filter
include my

include base in
theorem return_equals_vertical (d : ℕ) :
    (Z).val ((m:ℂ)+h-d-1) y x = vertical W s pos per C m h k d y x := by
  apply same_grade rd (return_at _ my wx d)
    (vertical_grade pos per data na ra pass hy hx my wx base d).1
  obtain ⟨N,_,stop⟩ := lower_cut (s := s) pos per h
  obtain ⟨t,⟨_,val⟩,ge⟩ := ((eventually_vertical pos per C k my wx).and
    (eventually_ge_atTop (max N m.toNat))).exists
  intro v dv
  rw [val d]
  exact finite_test pos per iv rd iq rq H p data na ra pass eq hy hx wx base
    (fun _ _ => W.L_one_pow_eq_zero my (by omega))
    (fun _ _ => stop x wx _ (by omega)) dv

theorem return_equals_modes {D : ℕ} (pd : 0 < D) (u : ℤ) :
    (Z).val ((u:ℂ)/D) y x = modes W s D (vertical W s pos per C) u y x := by
  by_cases ny : y = 0
  · subst y
    simp
  by_cases nx : x = 0
  · subst x
    simp
  obtain ⟨j,hj⟩ := offset pos data na ra hy my hx wx ny nx
  rw [read_mode pos pd _ my wx hj]
  exact return_read _ my wx _ (return_equals_vertical pos per iv rd iq rq H p data na ra
    pass eq hy hx my wx hj) _

#print axioms return_equals_vertical
#print axioms return_equals_modes
end MonsterRoute.PowerSectors.Desc
end
