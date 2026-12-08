import QuasiWard

/-! Testing the last interchange against a quasi-primary leaves only
the constant term of the translation at the output. -/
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


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)


variable (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (H)
local notation "Z" => genuine pos per iv rd iq rq H 0 (-1)
local notation "S" => firstSwap pos per H 0

theorem last_primary {h x} (wx : x ∈ s.twist.weight h) (y : B) {d : ℕ} {v : A}
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0) (q : ℂ) {N : ℕ}
    (stop : ∀ j ≥ N, (lower s^j) x = 0) :
    F.form ((Z).val q y x) v =
      omegaPhase (-1) q • (turn h • ∑ t ∈ range N, ((t.factorial:ℂ)⁻¹) •
        Q.form y ((S).val (2*h-q-2-t) 0 ((lower s^t) x) v)) := by
  have e := last_sum pos per iv rd iq rq H 0 wx y dv q stop
  rw [sum_eq_single 0] at e
  · simpa [coeff] using e
  · intro l _ ne
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
    simp [pow_succ (V.L 1),End.mul_apply,hv]
  · simp

theorem lowered_pair {m : ℤ} {d : ℕ} {w : B} {u v : A}
    (mw : w ∈ W.grading m) (hw : W.L 1 w = 0) (hu : V.L 1 u = 0)
    (dv : v ∈ V.grading d) (hv : V.L 1 v = 0) (y : B) (q h t : ℂ)
    (wt : (outgoing axis per (-1)).val q w u ∈ s.twist.weight h)
    {N : ℕ} (stop : ∀ j ≥ N, (lower s^j) ((outgoing axis per (-1)).val q w u) = 0) :
    F.form ((Z).val t y ((outgoing axis per (-1)).val q w u)) v =
      omegaPhase (-1) t • (turn h • ∑ j ∈ range N, cbinom (2*m-q-2) j •
        Q.form y ((S).val (2*h-t-2-j) 0 ((outgoing axis per (-1)).val (q+j) w u) v)) := by
  rw [last_primary H per iv rd iq rq wt y dv hv t stop]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  have e := congrArg (fun x => Q.form y ((S).val (2*h-t-2-j) 0 x v))
    (lower_out_pow axis per mw hw hu q j)
  simpa only [map_smul,LinearMap.smul_apply] using e

#print axioms lowered_pair
end MonsterRoute.PowerSectors.Desc
end
