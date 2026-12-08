import PairStress
import WardJets
import PairTranslation

/-! The same change of testing state in the iterate. Expanding the
extra powers once or twice produces the missing collision terms. -/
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

theorem fused_stress (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    {y w : B} {a t : ℤ} (ay : y ∈ W.grading a) (tw : w ∈ W.grading t)
    (u : A) (r m : ℤ) :
    V.L 1 (V.smul (R (W.smul y r w)) m u) =
      V.smul (R (W.smul y r w)) m (V.L 1 u) +
      V.smul (R (W.smul (W.L 1 y) r w)) m u +
      V.smul (R (W.smul y r (W.L 1 w))) m u +
      (2*(a:ℂ)) • (V.smul (R (W.smul y r w)) (m+1) u +
        V.smul (R (W.smul y (r+1) w)) m u) +
      (2*(t:ℂ)) • V.smul (R (W.smul y r w)) (m+1) u +
      ((V.smul (R (W.smul (W.L (-1) y) r w)) (m+2) u +
        V.smul (R (W.smul (W.L (-1) y) (r+1) w)) (m+1) u) +
        (V.smul (R (W.smul (W.L (-1) y) (r+1) w)) (m+1) u +
        V.smul (R (W.smul (W.L (-1) y) (r+2) w)) m u)) +
      V.smul (R (W.smul y r (W.L (-1) w))) (m+2) u := by
  rw [sub_eq_iff_eq_add.mp (V.L1_smul_comm _ _ _),← comm,← comm,← comm,
    sub_eq_iff_eq_add.mp (W.L_neg_one_deriv _ _ _),
    sub_eq_iff_eq_add.mp (W.L1_smul_comm _ _ _),
    W.L_zero_grading _ (W.smul_mem_grading ay tw r),W.L_zero_grading _ ay,
    translate_mode (l := r+1),add_sub_cancel_right]
  simp only [map_add,map_smul,PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_smul_left,
    Int.cast_sub,Int.cast_add,Int.cast_one]
  module

theorem fused_test_D (comm : ∀ m x, R (W.L m x) = V.L m (R x)) (y w : B) (u v : A) {a t : ℤ}
    (ay : y ∈ W.grading a) (tw : w ∈ W.grading t) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F y w u (V.L (-1) v) l p k =
    fusedRead (W := W) R F y w (V.L 1 u) v l p k +
    fusedRead (W := W) R F (W.L 1 y) w u v l p k +
    fusedRead (W := W) R F y (W.L 1 w) u v l p k +
    2*a * fusedRead (W := W) R F y w u v l (p+1) (k+1) +
    2*t * fusedRead (W := W) R F y w u v l (p+1) k +
    fusedRead (W := W) R F (W.L (-1) y) w u v l (p+2) (k+2) +
    fusedRead (W := W) R F y (W.L (-1) w) u v l (p+2) k := by
  unfold fusedRead
  rw [Jet.successor k (short_fused ..),Jet.successor_two k (short_fused ..)]
  refine Jet.seven _ _ _ _ (short_fused ..) (short_fused ..) (short_fused ..)
    (Jet.Short.nextSum' (short_fused ..)) (short_fused ..)
    (Jet.Short.nextSum' (Jet.Short.nextSum' (short_fused ..))) (short_fused ..) fun j => ?_
  simp only [Jet.nextSum,fusedAt,Nat.cast_add,Nat.cast_one,
    show l+((j:ℤ)+1) = l+j+1 by omega,show l+((j:ℤ)+1+1) = l+j+2 by omega,
    show p+1-j = p-j+1 by omega,show p+1-((j:ℤ)+1) = p-j by omega,
    show p+2-j = p-j+2 by omega,show p+2-((j:ℤ)+1) = p-j+1 by omega,
    show p+2-((j:ℤ)+1+1) = p-j by omega]
  rw [← F.virasoro_adj 1,fused_stress R comm ay tw]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

#print axioms fused_test_D
end MonsterRoute.PowerSectors.Desc
end
