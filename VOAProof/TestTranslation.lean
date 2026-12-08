import PairFits
import OrderedStress
import FusedStress
import InsertionModes
import ResidueBounds

/-! Stability under translation at the final state. The two increases
of the fractional mode number pay for the increase in weight at the
outer insertion. Thus the same cutoff survives the last induction. -/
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
variable (Z : IntertwiningOperator (along e) (fixedRow s pos) (fixedSource g))
    (O : IntertwiningOperator (along e) (fixedSource g) (fixedRow s pos))
    (R : B →ₗ[ℂ] A)
open Fractional.Jet (J Short)

def TestsAll (z : Aut W) (F : InvariantForm V) (j : ℕ) (b h : ℂ) (d : ℤ) (v : A) : Prop :=
  ∀ {a t c : ℤ} {y w : B} {u : A},
    y ∈ W.grading a → y ∈ part z b⁻¹ → w ∈ W.grading t → w ∈ part z b →
    u ∈ V.grading c → u ∈ part g h⁻¹ → PairMatch Z O R F j y w u v a t c d

variable {Z O R} {j : ℕ} {h : ℂ} {d : ℤ} {v : A}

theorem TestsAll.translate (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (test : TestsAll Z O R z F j b h (d-1) v) :
    TestsAll Z O R z F j b h d (V.L (-1) v) := by
  intro a t c y w u ay by' tw bw cu bu l p K ok high wt
  let _ : NeZero n := ⟨pos.ne'⟩
  have shift (r : ℤ) : (K+r*n+j)%n = 0 := by
    rw [show K+r*(n:ℤ)+j = (K+j)+r*n by ring,Int.add_mul_emod_self_right,ok]
  have rat1 : ((K+1*(n:ℤ):ℤ):ℂ)/n = (K:ℂ)/n+1 := by
    rw [Residue.shift_ratio,Int.cast_one]
  have rat2 : ((K+2*(n:ℤ):ℤ):ℂ)/n = (K:ℂ)/n+2 := by
    rw [Residue.shift_ratio,Int.cast_ofNat]
  have lowU := test ay by' tw bw (V.L_one_lower cu) (Lphase 1 bu)
  have lowY := test (W.L_one_lower ay) (Lphase 1 by') tw bw cu bu
  have lowW := test ay by' (W.L_one_lower tw) (Lphase 1 bw) cu bu
  have same := test ay by' tw bw cu bu
  have upY := test (L_neg_one_raise W ay) (Lphase (-1) by') tw bw cu bu
  have upW := test ay by' (L_neg_one_raise W tw) (Lphase (-1) bw) cu bu
  rw [ordered_test_D Z O y w u v ay tw,fused_test_D R comm y w u v ay tw,← rat1,← rat2,
    lowU l p K ok (by nlinarith) (by omega),
    lowY l p K ok (by nlinarith) (by omega),
    lowW l p K ok high (by omega),
    same l (p+1) _ (shift 1) (by nlinarith) (by omega),
    same l (p+1) K ok high (by omega),
    upY l (p+2) _ (shift 2) (by nlinarith) (by omega),
    upW l (p+2) K ok high (by omega)]

#print axioms TestsAll.translate
end MonsterRoute.PowerSectors.Desc
end
