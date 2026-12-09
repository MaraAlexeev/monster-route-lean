import RestrictArrow
import VOA.Modules.ZhuBijection

/-! A normalized table of ordinary intertwiners. The output label and
its equality proof are explicit, so no transports appear at the unit.
Coherence between distinct entries is a separate assertion. -/
noncomputable section
namespace MonsterRoute.Channels
open VOA
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {G : Type} [AddCommGroup G]

structure OrdinaryArrows (L : G → LWModule V) where
  unit : A ≃ₗ[ℂ] (L 0).carrier
  act : ∀ u k v, unit (V.smul u k v) = mode ((L 0).isMod.YM u) k (unit v)
  op : ∀ i j l, i+j=l → IntertwiningOperator (L i).isMod (L j).isMod (L l).isMod
  live : ∀ i j l e, op i j l e ≠ 0
  left : ∀ j (k : ℤ) u v, (op 0 j j (zero_add j)).1 k (unit u) v = mode ((L j).isMod.YM u) k v
  create : ∀ i u, (op i 0 i (add_zero i)).1 (-1) u (unit V.vacuum) = u ∧
    ∀ k : ℤ, 0 ≤ k → (op i 0 i (add_zero i)).1 k u (unit V.vacuum) = 0

end MonsterRoute.Channels
end
