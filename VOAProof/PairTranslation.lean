import PairReadings
import JetAffine
import VOA.Core.WeakAssoc

/-! Translation at the two inserted states. Both readings satisfy
the same two recurrences, with no primarity hypothesis. -/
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

theorem ordered_y (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F (W.L (-1) y) w u v l p k =
    -(l:ℂ) * orderedRead Z O F y w u v (l-1) p k -
      k * orderedRead Z O F y w u v l (p-1) (k-1) := by
  have h := short_ordered (F := F) Z O y w u v (l-1) p k
  have eq := Jet.outer_deriv l k h
  unfold orderedRead
  rw [Int.cast_sub,Int.cast_one]
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Jet.congr fun j => ?_
    simp only [orderedAt,io_translate,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Int.cast_sub,Int.cast_one,show k+l-j-1 = k+((l:ℂ)-1)-j by ring]
  congr 2
  refine Jet.congr fun j => ?_
  simp only [orderedAt,Int.cast_sub,Int.cast_one,
    show k-1+(l:ℂ) = k+((l:ℂ)-1) by ring,show (p:ℂ)-1-(k-1) = p-k by ring]

theorem ordered_w (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F y (W.L (-1) w) u v l p k =
    (l:ℂ) * orderedRead Z O F y w u v (l-1) p k -
      (p-k) * orderedRead Z O F y w u v l (p-1) k := by
  have h := short_ordered (F := F) Z O y w u v l (p-1) k
  have eq := Jet.inner_deriv l (p-k) h
  unfold orderedRead
  rw [Int.cast_sub,Int.cast_one]
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Jet.congr fun j => ?_
    simp only [orderedAt,io_translate,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Int.cast_sub,Int.cast_one,show (p:ℂ)-k+j-1 = p-1-k+j by ring]
  congr 2
  refine Jet.congr fun j => ?_
  simp only [orderedAt,Int.cast_sub,Int.cast_one,Nat.cast_add,Nat.cast_one,
    show k+(l:ℂ)-(j+1) = k+(l-1)-j by ring,show (p:ℂ)-1-k+(j+1) = p-k+j by ring]

theorem translate_mode (y w : B) (l : ℤ) :
    W.smul (W.L (-1) y) l w = -(l:ℂ) • W.smul y (l-1) w := by
  rw [← W.T_eq_Lneg1,W.smul_T_apply,← Int.cast_smul_eq_zsmul ℂ,Int.cast_neg]

theorem fused_y (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F (W.L (-1) y) w u v l p k =
    -(l:ℂ) * fusedRead (W := W) R F y w u v (l-1) p k -
      k * fusedRead (W := W) R F y w u v l (p-1) (k-1) := by
  have h := short_fused (W := W) (F := F) R y w u v (l-1) p
  refine Eq.trans ?_ ((Jet.first_iterate l k h).trans ?_)
  · refine Jet.congr fun j => ?_
    simp only [fusedAt,translate_mode,map_smul,PreVertexAlgebra.smul_smul_left,
      LinearMap.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_natCast,
      show l+(j:ℤ)-1 = l-1+j by omega]
  unfold fusedRead
  congr 2
  refine Jet.congr fun j => ?_
  simp only [fusedAt,Nat.cast_add,Nat.cast_one,
    show l-1+((j:ℤ)+1) = l+j by omega,show p-((j:ℤ)+1) = p-1-j by omega]

theorem fused_w (comm : ∀ m x, R (W.L m x) = V.L m (R x))
    (y w : B) (u v : A) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F y (W.L (-1) w) u v l p k =
    (l:ℂ) * fusedRead (W := W) R F y w u v (l-1) p k -
      (p-k) * fusedRead (W := W) R F y w u v l (p-1) k := by
  have h := short_fused (W := W) (F := F) R y w u v (l-1) p
  refine Eq.trans ?_ ((Jet.second_iterate l k p h).trans ?_)
  · refine Jet.congr fun j => ?_
    have a : W.smul y (l+j) (W.L (-1) w) =
        W.L (-1) (W.smul y (l+j) w) + ((l+(j:ℤ):ℤ):ℂ) • W.smul y (l+j-1) w := by
      rw [← W.T_eq_Lneg1,W.smul_comm_T,Int.cast_smul_eq_zsmul]
    simp only [fusedAt,a,map_add,map_smul,comm,translate_mode,
      PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_smul_left,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_sub,
      Int.cast_natCast,Nat.cast_add,Nat.cast_one,show l-1+((j:ℤ)+1) = l+j by omega,
      show p-((j:ℤ)+1) = p-j-1 by omega,show l+(j:ℤ)-1 = l-1+j by omega]
  unfold fusedRead
  congr 2
  refine Jet.congr fun j => ?_
  simp only [fusedAt,Nat.cast_add,Nat.cast_one,
    show l-1+((j:ℤ)+1) = l+j by omega,show p-((j:ℤ)+1) = p-1-j by omega]

#print axioms ordered_y
#print axioms ordered_w
#print axioms fused_y
#print axioms fused_w
end MonsterRoute.PowerSectors.Desc
end
