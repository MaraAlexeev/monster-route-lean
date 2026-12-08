import ReverseFixed
import InteriorModes

/-! When the second insertion is fixed, the finite prediction
recursion evaluates the original action on the twisted row. -/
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


open VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))

open Fractional.Recovery
local notation "X" => fixedRow s pos

theorem grid_shift (pos : 0 < n) (k m : ℤ) :
    ((k+m*n:ℤ):ℂ)/n = (k:ℂ)/n+m := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ nn]

theorem neutral_expand (nb : b ≠ 0)
    (fx : ∀ v, z (e.f v) = e.f v)
    {u} (bu : u ∈ part z b⁻¹) (v : (orbifold (Subgroup.zpowers g)).carrier)
    (x : s.carrier) (a K B' : ℤ) (prod : ∀ k ≥ a, W.smul u k (e.f v) = 0)
    (cu : ∀ i : ℕ, Z.val ((K:ℂ)/n+i) u x = 0)
    (cv : ∀ k : ℤ, B' ≤ k*n → mode ((X).YM v) k x = 0)
    (d : ℕ) (l q : ℤ) (large : B' ≤ q*n+d) :
    expand W n (fun w k => singles Z z b k w x) u (e.f v) a K B' d l (q*n) =
      Z.val (l+(K:ℂ)/n) u (mode ((X).YM v) q x) := by
  have ge (i : ℕ) : (i:ℤ) ≤ i*n := le_mul_of_one_le_right (by omega) (by omega)
  induction d generalizing l q with
  | zero => rw [expand,cv _ (by omega),map_zero]
  | succ d ih =>
    rw [expand]
    split
    · rename_i high
      rw [cv _ high,map_zero]
    rw [neutral_step Z u v x l q _ (width a B' l (q*n)) cu
      (fun i hi => cv _ (by rw [add_mul]; have := ge i; unfold width at hi; omega))
      (fun i hi => prod _ (by unfold width at hi; omega))]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have h : W.smul u (l+i) (e.f v) ∈ part z b⁻¹ := by
        simpa only [mul_one] using multiply bu (fixed.mpr (fx v)) (l+i)
      change _ • Z.val (((K+q*n-i*n:ℤ):ℂ)/n)
        (avg z n b⁻¹ (W.smul u (l+i) (e.f v))) x = _
      rw [avg_self pos (inv_ne_zero nb) h,
        show K+q*(n:ℤ)-i*n = K+(q-i)*n by ring,grid_shift pos,Int.cast_sub,Int.cast_natCast,← add_sub_assoc]
    · refine sum_congr rfl fun i _ => ?_
      rw [← add_mul,ih _ _ (by rw [add_mul]; have := ge (i+1); omega),Int.cast_sub,Int.cast_natCast,
        sub_add_eq_add_sub]

#print axioms neutral_expand
end MonsterRoute.PowerSectors.Desc
end
