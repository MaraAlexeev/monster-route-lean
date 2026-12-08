import TwoArrows
import VOA.Modularity.ZhuAssembly

/-! The neutral embedding is forced by the old weak module and its
projection. Simplicity of the neutral row promotes agreement on the
old generators to agreement on every old field. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Stress U vac T} {W : VertexOperatorAlgebra B} {N : ℕ} [NeZero N]

namespace Old
variable (E : Old C W)

def j : B →ₗ[ℂ] A where
  toFun := fun u => E.M.YM u 0 vac
  map_add' := by intro x y;rw [map_add];rfl
  map_smul' := by intro a x;rw [map_smul,RingHom.id_apply];rfl

theorem left (u) : E.q (E.j u) = u := by
  change E.q (E.M.act u (-1) vac) = _
  rw [E.act,E.unit,W.smul_vacuum_neg_one]

theorem unit_j : E.j W.vacuum = vac := by
  change E.M.YM W.vacuum 0 vac = _
  rw [E.M.vacuum_YM]
  simp

structure Base (D : Rows C N) : Prop where
  live : W.vacuum ≠ 0
  supplied : ∀ a ∈ U, ∃ u, E.M.YM u = a
  neutral : ∀ u k x, D.toBlocks.In 0 x → D.toBlocks.In 0 (E.M.act u k x)

namespace Base
variable {E} {D : Rows C N} (H : E.Base D)
include H

theorem inside (u) : D.toBlocks.In 0 (E.j u) := by
  change D.toBlocks.In 0 (E.M.YM u 0 vac)
  simpa only [WeakModule.act_def,mode_apply,neg_neg,sub_self] using H.neutral u (-1) _ D.unit

theorem detect (x) (m : D.toBlocks.In 0 x) (z : E.q x = 0) : x = 0 := by
  by_contra n
  have k := D.simple 0 (LinearMap.ker E.q) (by
    intro a h p y _ w
    obtain ⟨u,rfl⟩ := H.supplied a h
    rw [LinearMap.mem_ker] at w ⊢
    change E.q (E.M.act u p y) = _
    rw [E.act,w,W.smul_zero_right]) ⟨x,m,z,n⟩ vac D.unit
  exact H.live (E.unit.symm.trans k)

theorem right (x) (m : D.toBlocks.In 0 x) : E.j (E.q x) = x := by
  apply sub_eq_zero.mp
  exact H.detect _ ((row D.toBlocks 0).sub_mem (H.inside _) m) (by rw [map_sub,E.left,sub_self])

theorem action (u k v) : E.j (W.smul u k v) = E.M.act u k (E.j v) := by
  have t := H.right _ (H.neutral u k _ (H.inside v))
  rwa [E.act,E.left] at t

theorem all_old (R : Adjacent D) (u) : R.algebra.Y (E.j u) = E.M.YM u := by
  let V := R.algebra
  let K := LinearMap.ker (V.Y - E.M.YM.comp E.q)
  have good (x) (m : D.toBlocks.In 0 x) : x ∈ K := by
    refine D.simple 0 K ?_ ⟨vac,D.unit,?_,D.live⟩ x m
    · intro a h k y my hy
      obtain ⟨v,e⟩ := H.supplied a h
      subst a
      have f : V.Y (E.j v) = E.M.YM v := R.old _ h
      have w : V.Y y = E.M.YM (E.q y) := by
        change V.Y y - E.M.YM (E.q y) = 0 at hy
        exact sub_eq_zero.mp hy
      change V.Y (E.M.act v k y) - E.M.YM (E.q (E.M.act v k y)) = 0
      apply sub_eq_zero.mpr
      rw [E.act,show E.M.act v k y = V.smul (E.j v) k y by rw [PreVertexAlgebra.smul_def,f];rfl]
      funext p
      apply LinearMap.ext
      intro z
      have t := VOA.mode_iterate (adjointWeakModule V) (E.j v) y z k (-p-1)
      have s := VOA.mode_iterate E.M v (E.q y) z k (-p-1)
      change mode (V.Y _) _ _ = _ at t
      simp only [show (adjointWeakModule V).YM = V.Y from rfl,f,w] at t
      have q := t.trans s.symm
      simpa only [mode_apply,show -(-p-1)-1 = p by ring] using q
    · change V.Y V.vacuum - E.M.YM (E.q vac) = 0
      rw [V.vacuum_Y,E.unit,E.M.vacuum_YM,sub_self]
  have t := good _ (H.inside u)
  change V.Y (E.j u) - E.M.YM (E.q (E.j u)) = 0 at t
  rw [E.left] at t
  exact sub_eq_zero.mp t

#print axioms all_old
end Base
end Old
end MonsterRoute.Seeds
