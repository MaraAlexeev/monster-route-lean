import GenuineReturns
import FirstExpansion
import VerticalSeries

/-! Expand the last rotation and the middle adjoint in a single
matrix element. The output grade bounds the outer translation. -/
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

theorem last_sum {h x} (wx : x ∈ s.twist.weight h) (y : B) {d : ℕ} {v : A}
    (dv : v ∈ V.grading d) (q : ℂ) {N : ℕ} (stop : ∀ j ≥ N, (lower s^j) x = 0) :
    F.form ((Z).val q y x) v =
      omegaPhase (-p-1) q • ∑ l ∈ range (d+1), coeff l •
        (turn h • ∑ t ∈ range N, ((t.factorial:ℂ)⁻¹) •
          Q.form y ((Y).val (2*h-(q+l)-2-t) 0 ((lower s^t) x) ((V.L 1^l) v))) := by
  let f := sourceForm g iv rd
  let b' := alongForm e iq rq
  let X := fixedRow s pos
  let I := middle f b' X Y
  have trans : Lm1 (fixedSource g).toWeakModule = V.L (-1) := rfl
  have low : L1m X = lower s := by
    ext w
    change mode (restrictedY s (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 2 w = _
    rw [restricted_mode]
    rfl
  have flip (u : A) : F.form.flip v u = F.form u v := rfl
  have kill (l : ℕ) (hl : l ≥ d+1) (u : A) :
      F.form.flip v ((Lm1 (fixedSource g).toWeakModule ^ l) u) = 0 := by
    rw [trans,flip,move_right,V.L_one_pow_eq_zero dv (by omega),map_zero]
  refine (skew_expansion I (-p-1) (v := x) (x := y) (middle_plain f b' X Y x y)
    q (F.form.flip v) (d+1) kill).trans ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [trans,flip,move_right]
  have eq := middle_sum f b' X Y (x := x) (h := h) wx y ((V.L 1^l) v) (q+l)
    (N := N) (by rwa [low])
  rw [low] at eq
  exact congrArg (fun a : ℂ => coeff l • a) eq

#print axioms last_sum
end MonsterRoute.PowerSectors.Desc
end
