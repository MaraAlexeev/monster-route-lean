import PairReadings

/-! Additivity at all four external states, using truncation before
distributing each finite coefficient sum. -/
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

theorem ordered_add_y (y w : B) (u v : A) (t : B) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F (y+t) w u v l p k =
    orderedRead Z O F y w u v l p k + orderedRead Z O F t w u v l p k := by
  unfold orderedRead
  rw [← Jet.plus _ _ (short_ordered Z O (F := F) y w u v l p k) (short_ordered Z O (F := F) t w u v l p k)]
  refine Jet.congr fun j => ?_
  simp only [orderedAt,map_add,LinearMap.add_apply]

theorem fused_add_y (y w : B) (u v : A) (t : B) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F (y+t) w u v l p k =
    fusedRead (W := W) R F y w u v l p k + fusedRead (W := W) R F t w u v l p k := by
  unfold fusedRead
  rw [← Jet.plus _ _ (short_fused R (F := F) y w u v l p) (short_fused R (F := F) t w u v l p)]
  refine Jet.congr fun j => ?_
  simp only [fusedAt,map_add,LinearMap.add_apply,PreVertexAlgebra.smul_add_left]

theorem ordered_add_w (y w : B) (u v : A) (t : B) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F y (w+t) u v l p k =
    orderedRead Z O F y w u v l p k + orderedRead Z O F y t u v l p k := by
  unfold orderedRead
  rw [← Jet.plus _ _ (short_ordered Z O (F := F) y w u v l p k) (short_ordered Z O (F := F) y t u v l p k)]
  refine Jet.congr fun j => ?_
  simp only [orderedAt,map_add,LinearMap.add_apply]

theorem fused_add_w (y w : B) (u v : A) (t : B) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F y (w+t) u v l p k =
    fusedRead (W := W) R F y w u v l p k + fusedRead (W := W) R F y t u v l p k := by
  unfold fusedRead
  rw [← Jet.plus _ _ (short_fused R (F := F) y w u v l p) (short_fused R (F := F) y t u v l p)]
  refine Jet.congr fun j => ?_
  simp only [fusedAt,map_add,LinearMap.add_apply,PreVertexAlgebra.smul_add_left,PreVertexAlgebra.smul_add_right]

theorem ordered_add_u (y w : B) (u v : A) (t : A) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F y w (u+t) v l p k =
    orderedRead Z O F y w u v l p k + orderedRead Z O F y w t v l p k := by
  unfold orderedRead
  rw [← Jet.plus _ _ (short_ordered Z O (F := F) y w u v l p k) (short_ordered Z O (F := F) y w t v l p k)]
  refine Jet.congr fun j => ?_
  simp only [orderedAt,map_add,LinearMap.add_apply]

theorem fused_add_u (y w : B) (u v : A) (t : A) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F y w (u+t) v l p k =
    fusedRead (W := W) R F y w u v l p k + fusedRead (W := W) R F y w t v l p k := by
  unfold fusedRead
  rw [← Jet.plus _ _ (short_fused R (F := F) y w u v l p) (short_fused R (F := F) y w t v l p)]
  refine Jet.congr fun j => ?_
  simp only [fusedAt,map_add,LinearMap.add_apply,PreVertexAlgebra.smul_add_right]

theorem ordered_add_v (y w : B) (u v : A) (t : A) (l p : ℤ) (k : ℂ) :
    orderedRead Z O F y w u (v+t) l p k =
    orderedRead Z O F y w u v l p k + orderedRead Z O F y w u t l p k := by
  unfold orderedRead
  rw [← Jet.plus _ _ (short_ordered Z O (F := F) y w u v l p k) (short_ordered Z O (F := F) y w u t l p k)]
  refine Jet.congr fun j => ?_
  simp only [orderedAt,map_add]

theorem fused_add_v (y w : B) (u v : A) (t : A) (l p : ℤ) (k : ℂ) :
    fusedRead (W := W) R F y w u (v+t) l p k =
    fusedRead (W := W) R F y w u v l p k + fusedRead (W := W) R F y w u t l p k := by
  unfold fusedRead
  rw [← Jet.plus _ _ (short_fused R (F := F) y w u v l p) (short_fused R (F := F) y w u t l p)]
  refine Jet.congr fun j => ?_
  simp only [fusedAt,map_add]

#print axioms ordered_add_v
#print axioms fused_add_v
end MonsterRoute.PowerSectors.Desc
end
