import ReadAll
import SwapExpansion

/-! Read the first rotation on an arbitrary descendant by moving all
translations onto the testing vector. -/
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

theorem first_sum (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (iv : F.IsFullyInvariant) (pos : 0 < n) (per : g^n = 1)
    (row : Row s r) (H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule)
    (eq : ∀ x, H.toLinearMap x ∈ part z b ∧ P (H.toLinearMap x) = projects r n 1 x)
    (p : ℤ) {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k : ℤ)
    {v d} (dv : v ∈ V.grading d) {M : ℕ} (stop : ∀ j ≥ M, (W.L 1^j) y = 0) :
    Q.form y ((firstSwap pos per H p).val ((k:ℂ)/n) 0 x v) =
      omegaPhase p ((k:ℂ)/n) • ∑ j ∈ range M, coeff j •
        F.form (tensorAt data na ra (k+j*n) d ((W.L 1^j) y) x) v := by
  have trans : Lm1 (along e).toWeakModule = W.L (-1) := by
    ext w
    change W.smul (e.f (orbifoldVOA (Subgroup.zpowers g)).conformalVector) 0 w = _
    rw [e.conformal]
    rfl
  have kill (j : ℕ) (hj : j ≥ M) (w : B) :
      Q.form y ((Lm1 (along e).toWeakModule ^ j) w) = 0 := by
    rw [trans,move_left,stop j hj,map_zero,LinearMap.zero_apply]
  unfold firstSwap
  rw [skew_expansion _ _ (fun _ _ => map_zero H.toLinearMap) _ _ M kill]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [trans,move_left,postcompose_apply,
    read_all data na ra iv pos per row H.toLinearMap eq (L_phase 1 hy j) hx _ dv]
  change coeff j • Q.form _ (H.toLinearMap (horizontal s ((k:ℂ)/n+j) v x)) = _
  rw [← Int.cast_natCast j,on_step pos]

#print axioms first_sum
end MonsterRoute.PowerSectors.Desc
end
