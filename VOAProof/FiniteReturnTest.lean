import LastExpansion
import TestedCoefficient
import CancelTurns

/-! The three finite sums from the adjoint and the two rotations are
exactly the three sums in the explicit descendant formula. -/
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

include base in
theorem finite_test {M N : ℕ} (sy : ∀ j ≥ M, (W.L 1^j) y = 0)
    (sx : ∀ t ≥ N, (lower s^t) x = 0) {d : ℕ} {v : A} (dv : v ∈ V.grading d) :
    F.form ((Z).val ((m:ℂ)+h-d-1) y x) v =
      F.form (turn h • coefficient W s C k M N d y x) v := by
  rw [last_sum pos per iv rd iq rq H p wx y dv _ sx,map_smul,LinearMap.smul_apply,
    tested_coefficient,← cancel_turns p m h (turn h) N d]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  apply congrArg (fun u : ℂ => coeff l • (turn h • u))
  refine sum_congr rfl fun t _ => ?_
  apply congrArg (fun u : ℂ => ((t.factorial:ℂ)⁻¹) • u)
  have a' := first_sum data na ra iv pos per pass.row H eq p hy (lower_phase pass.row hx t)
    (k+((d:ℤ)-l-t)*n) (V.L_one_pow_mem dv l) sy
  rw [return_index pos base] at a'
  rw [show 2*h-((m:ℂ)+h-d-1+l)-2-t = h-m-1+d-l-t by ring]
  exact a'

#print axioms finite_test
end MonsterRoute.PowerSectors.Desc
end
