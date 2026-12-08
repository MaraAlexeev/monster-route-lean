import PairStress
import WardJets

/-! Move the derivative of the testing state through the ordered pair. -/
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

theorem ordered_test_D (y w : B) (u v : A) {a t : ℤ}
    (ay : y ∈ W.grading a) (tw : w ∈ W.grading t) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F y w u (V.L (-1) v) l p k =
    orderedRead Z O F y w (V.L 1 u) v l p k +
    orderedRead Z O F (W.L 1 y) w u v l p k +
    orderedRead Z O F y (W.L 1 w) u v l p k +
    2*a * orderedRead Z O F y w u v l (p+1) (k+1) +
    2*t * orderedRead Z O F y w u v l (p+1) k +
    orderedRead Z O F (W.L (-1) y) w u v l (p+2) (k+2) +
    orderedRead Z O F y (W.L (-1) w) u v l (p+2) k := by
  unfold orderedRead
  refine Jet.seven _ _ _ _ (short_ordered ..) (short_ordered ..) (short_ordered ..)
    (short_ordered ..) (short_ordered ..) (short_ordered ..) (short_ordered ..) fun j => ?_
  let q := k+l-j
  let m := (p:ℂ)-k+j
  have eq := F.virasoro_adj 1 (Z.val q y (O.val m w u)) v
  change F.form (stressMode (fixedSource g) 1 _) v = _ at eq
  rw [io_H Z _ ay,io_H O _ tw] at eq
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at eq
  simp only [orderedAt,Int.cast_add,Int.cast_one,Int.cast_ofNat,
    show (p:ℂ)+1-(k+1) = p-k by ring,show (p:ℂ)+2-(k+2) = p-k by ring,
    show (p:ℂ)+1-k+j = m+1 by unfold m;ring,show (p:ℂ)+2-k+j = m+2 by unfold m;ring,
    show k+1+(l:ℂ)-j = q+1 by unfold q;ring,show k+2+(l:ℂ)-j = q+2 by unfold q;ring]
  change F.form (Z.val q y (O.val m w u)) (V.L (-1) v) = _
  rw [← eq]
  rw [show stressMode (fixedSource g) 1 u = V.L 1 u from rfl]
  unfold q m
  ring

#print axioms ordered_test_D
end MonsterRoute.PowerSectors.Desc
end
