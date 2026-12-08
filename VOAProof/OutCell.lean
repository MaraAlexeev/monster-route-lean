import BaseRead
import PairVector

/-! The ordinary outgoing field takes values in the expected cell.
The phase and the weight are both needed to use the finite decoder. -/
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
open Fractional.Recovery
namespace ReturnGrid
variable {T : ReturnGrid e n} {j : Fin n} (C : T.Column j)

variable (i : Fin n)
    {H : (fixedRow (T.rows i).X T.pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e T.z (T.a^i.val) (T.rows i).X (T.rows i).R (T.rows i).L T.pos H)
local notation "O" => outgoing axis T.per (-1)

theorem outgoing_cell (w : B) (x : T.cell j T.baseIndex) (q : ℤ) :
    (O).val ((q:ℂ)/n) w (T.output j x) ∈ T.cell j i := by
  by_cases eq : (O).val ((q:ℂ)/n) w (T.output j x) = 0
  · rw [eq]
    exact Submodule.zero_mem _
  exact End.mem_eigenspace_iff.mpr (outgoing_support axis T.per (-1) (T.output_phase x) eq).1

def outCell (w : B) (x : T.cell j T.baseIndex) (q : ℤ) : T.cell j i :=
  ⟨_,outgoing_cell i axis w x q⟩

theorem out_weight {t c : ℤ} {w : B} (tw : w ∈ W.grading t) (x : T.cell j T.baseIndex)
    (cu : T.output j x ∈ V.grading c) (q : ℤ) :
    (outCell i axis w x q).val ∈ (T.rows i).X.twist.weight ((c:ℂ)+t-q/n-1) := by
  rw [add_comm (c:ℂ)]
  exact outgoing_weight (O) tw cu _

theorem out_cut {t c : ℤ} {w : B} (tw : w ∈ W.grading t) (x : T.cell j T.baseIndex)
    (cu : T.output j x ∈ V.grading c) (q : ℤ) (high : Recovery.bound n 0 (c:ℂ) t ≤ q) :
    outCell i axis w x q = 0 := by
  by_contra ne
  have wt := out_weight i axis tw x cu q
  have low := (T.rows i).low.trans ((T.rows i).X.low _ (fun eq => ne (Subtype.ext (eq.le wt))))
  simp only [Complex.sub_re,Complex.add_re,Complex.intCast_re,Complex.one_re,
    ← Complex.ofReal_natCast,Complex.div_ofReal_re] at low
  have h : (n:ℝ)*((c:ℝ)+t) ≤ q := by
    simpa only [Complex.intCast_re,sub_zero] using (Int.ceil_le.mp high)
  have pn : (0:ℝ) < n := by exact_mod_cast T.pos
  have p : (c:ℝ)+t ≤ q/n := (le_div_iff₀ pn).mpr (by rwa [mul_comm])
  linarith

#print axioms out_cut
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
