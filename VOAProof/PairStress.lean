import PairReadings
import VOA.Core.InvariantFormAdjoint

/-! Global conformal changes of coordinates for a single field over
the common fixed algebra. The middle module can be a whole twist row. -/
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

local notation "U" => orbifoldVOA (Subgroup.zpowers g)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]


def stressMode {E : Type} [AddCommGroup E] [Module ℂ E] {T : VertexOperatorAlgebra E}
    (X : OrdVModule T M) (m : ℤ) : End ℂ M :=
  mode (X.YM T.conformalVector) (m+1)

theorem along_mode (m : ℤ) (y : B) :
    mode ((along e).YM (U).conformalVector) m y = W.L (m-1) y := by
  change W.smul (e.f (U).conformalVector) m y = W.smul W.conformalVector (m-1+1) y
  rw [e.conformal,sub_add_cancel]

theorem io_D {X : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) M}
    {Y : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) N}
    (I : IntertwiningOperator (along e) X Y) (q : ℂ) (y : B) (x : M) :
    stressMode (T := orbifoldVOA (Subgroup.zpowers g)) Y (-1) (I.val q y x) =
      I.val q (W.L (-1) y) x + I.val q y (stressMode (T := orbifoldVOA (Subgroup.zpowers g)) X (-1) x) := by
  apply sub_eq_iff_eq_add.mp
  have h := I.property.commutator (U).conformalVector y x 0 q
  rw [finsum_eq_single _ (0:ℤ)] at h
  · simpa only [stressMode,neg_add_cancel,cbz_zero,one_smul,Int.cast_zero,zero_add,sub_zero,along_mode,zero_sub] using h
  intro i hi
  simp [cbz_zero_left,hi]

theorem io_H {X : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) M}
    {Y : OrdVModule (orbifoldVOA (Subgroup.zpowers g)) N}
    (I : IntertwiningOperator (along e) X Y) (q : ℂ) {a : ℤ} {y : B}
    (ay : y ∈ W.grading a) (x : M) :
    stressMode (T := orbifoldVOA (Subgroup.zpowers g)) Y 1 (I.val q y x) =
      I.val (q+2) (W.L (-1) y) x + (2*(a:ℂ)) • I.val (q+1) y x +
        I.val q (W.L 1 y) x + I.val q y (stressMode (T := orbifoldVOA (Subgroup.zpowers g)) X 1 x) := by
  apply sub_eq_iff_eq_add.mp
  have h := I.property.commutator (U).conformalVector y x 2 q
  rw [finsum_eq_sum_of_support_subset _ (s := ({0,1,2}:Finset ℤ))] at h
  · have c : cbz 2 1 = 2 := by simpa using! cbz_natCast_eq_choose (show 1 ≤ 2 by omega)
    have d : cbz 2 2 = 1 := by simpa using! cbz_natCast_eq_choose (show 2 ≤ 2 by omega)
    rw [sum_insert (by simp),sum_insert (by simp),sum_singleton,cbz_zero,c,d,
      one_smul,one_smul,along_mode,along_mode,along_mode,zero_sub,sub_self,
      show (2:ℤ)-1 = 1 by decide,W.L_zero_grading _ ay,map_smul,LinearMap.smul_apply,smul_smul,
      ← add_assoc,Int.cast_zero,sub_zero,Int.cast_one,show ((2:ℤ):ℂ)+q-1 = q+1 by push_cast;ring,
      show ((2:ℤ):ℂ)+q-((2:ℤ):ℂ) = q by ring,
      show ((2:ℤ):ℂ)+q = q+2 by push_cast;ring] at h
    exact h
  intro j hj
  by_contra out
  apply hj
  have a : j ≠ 0 := fun e => out (show j ∈ ({0,1,2}:Finset ℤ) by simp [e])
  have b : j ≠ 1 := fun e => out (show j ∈ ({0,1,2}:Finset ℤ) by simp [e])
  have c : j ≠ 2 := fun e => out (show j ∈ ({0,1,2}:Finset ℤ) by simp [e])
  dsimp only
  rcases lt_or_ge j 0 with neg|ge
  · rw [cbz_apply_neg _ neg,zero_smul]
  · rw [cbz_eq_zero_of_lt (by omega) (by omega : (2:ℤ) < j),zero_smul]

#print axioms io_D
#print axioms io_H
end MonsterRoute.PowerSectors.Desc
end
