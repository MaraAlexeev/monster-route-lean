import SkewPair
import ColumnHom
import ShortPhases
import VOA.Modules.LogTensorPostcompose

/-! In the first swap, pair the translated series with an input killed
by L₁. All output translations of positive order then disappear. -/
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


open VOA.LogTensor
variable {e : ExtendsFixed g W}

def firstSwap (pos : 0 < n) (per : g^n = 1)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule) (p : ℤ) :=
  omegaEquiv _ _ _ p (postcompose H (horizontalIO s pos per))

theorem first_read (pos : 0 < n) (per : g^n = 1)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule) (p : ℤ)
    {y} (short : W.L 1 y = 0) (x : s.carrier) (v : A) (k : ℤ) :
    Q.form y ((firstSwap pos per H p).val ((k:ℂ)/n) 0 x v) =
      omegaPhase p ((k:ℂ)/n) • Q.form y (H.toLinearMap (s.twist.YM v k x)) := by
  have kill (w : B) : Q.form y (Lm1 (along e).toWeakModule w) = 0 := by
    have eq : Lm1 (along e).toWeakModule w = W.L (-1) w := by
      change W.smul (e.f (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 w = _
      rw [e.conformal]
      rfl
    have t := Q.virasoro_adj 1 y w
    rw [short,map_zero,LinearMap.zero_apply] at t
    rw [eq]
    exact t.symm
  unfold firstSwap
  rw [skew_test _ _ _ _ _ kill,postcompose_apply]
  · change omegaPhase _ _ • Q.form y (H.toLinearMap (horizontal s ((k:ℂ)/n) v x)) = _
    rw [on_grid pos]
  · intro q j
    exact map_zero H.toLinearMap

theorem first_live (pos : 0 < n) (per : g^n = 1)
    (iq : Q.IsFullyInvariant) (rq : Q.leftRadical = ⊥)
    (pz : z^n = 1) (na : a ≠ 0) (ra : a^n = 1) (nb : b ≠ 0) (rb : b^n = 1)
    (row : Row s r) (im : LinearMap.range P = piece s r ⟨0,pos⟩)
    (inj : ∀ w, z w = b • w → P w = 0 → w = 0)
    (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    (p : ℤ) {y x} (hy : y ∈ part z b⁻¹) (ny : y ≠ 0) (short : W.L 1 y = 0)
    (hx : r x = a • x) (nx : x ≠ 0) :
    ∃ q v, Q.form y ((firstSwap pos per H p).val q 0 x v) ≠ 0 := by
  have fix (w : B) : r (P w) = P w := by
    have h : P w ∈ LinearMap.range P := ⟨w,rfl⟩
    rw [im,piece,End.mem_eigenspace_iff] at h
    simpa using h
  have left (w) (bw : w ∈ part z b) : H.toLinearMap (P w) = w := by
    apply sub_eq_zero.mp
    apply inj _ (mem.mp ((part z b).sub_mem (eq _).1 bw))
    rw [map_sub,(eq _).2,keeps pos one_ne_zero (by simpa using fix w),sub_self]
  obtain ⟨k,_,v,_,_,ne⟩ := three_live iq rq pos per pz na ra nb rb row.lift.act P H.toLinearMap
    (fun w _ => fix w) left hx nx hy ny
  exact ⟨(k:ℂ)/n,v,by rw [first_read pos per H p short]; exact smul_ne_zero (omegaPhase_ne_zero _ _) ne⟩

#print axioms first_read
#print axioms first_live
end MonsterRoute.PowerSectors.Desc
end
