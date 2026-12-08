import ChannelJacobi

/-! Jacobi is additive in the three vector arguments. Each of
the three component sums is finite by ordinary truncation. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA Module
set_option maxHeartbeats 1200000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {Y : A →ₗ[ℂ] ℤ → End ℂ M} {N : ℕ}
    {u v : A} {x : M} {l k m : ℤ} (pos : 0 < N) (cut : Truncated Y)

include pos cut

private theorem plus {a b c d : A} {y z : M}
    (h : Identity V Y N a b y l k m) (g : Identity V Y N c d z l k m)
    (p : ∀ i, direct Y N u v x l k m i =
      direct Y N a b y l k m i + direct Y N c d z l k m i)
    (q : ∀ i, direct Y N v u x l m k i =
      direct Y N b a y l m k i + direct Y N d c z l m k i)
    (r : ∀ i, back V Y N u v x l k m i =
      back V Y N a b y l k m i + back V Y N c d z l k m i) :
    Identity V Y N u v x l k m := by
  rw [identity_iff V Y N _ _ _ pos cut] at h g ⊢
  simp_rw [p,q,r]
  rw [finsum_add_distrib (direct_fin Y N _ _ _ pos cut ..) (direct_fin Y N _ _ _ pos cut ..),
    finsum_add_distrib (direct_fin Y N _ _ _ pos cut ..) (direct_fin Y N _ _ _ pos cut ..),
    finsum_add_distrib (back_fin ..) (back_fin ..),← h,← g,smul_add]
  abel

theorem Identity.first {w : A} (h : Identity V Y N u v x l k m)
    (g : Identity V Y N w v x l k m) : Identity V Y N (u+w) v x l k m := by
  apply plus pos cut h g <;> intro i <;>
    simp only [direct,back,PreVertexAlgebra.smul_add_left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem Identity.second {w : A} (h : Identity V Y N u v x l k m)
    (g : Identity V Y N u w x l k m) : Identity V Y N u (v+w) x l k m := by
  apply plus pos cut h g <;> intro i <;>
    simp only [direct,back,PreVertexAlgebra.smul_add_right,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem Identity.last {y : M} (h : Identity V Y N u v x l k m)
    (g : Identity V Y N u v y l k m) : Identity V Y N u v (x+y) l k m := by
  apply plus pos cut h g <;> intro i <;> simp only [direct,back,map_add,smul_add]

#print axioms Identity.first
#print axioms Identity.second
#print axioms Identity.last
end MonsterRoute.Channels
