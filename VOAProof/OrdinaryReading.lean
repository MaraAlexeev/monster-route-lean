import OrdinaryPlacement
import SeedOrbit

/-! A single ordinary map to the original even sample supplies the
reading on the direct sum. The vacuum functional is automatic. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Fractional.Column Module RowSum
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {g h : Aut leechVOA} {n : ℕ} [NeZero n]
    {M : ZMod (2*n) → LWModule (fixedTheory (g*h))}

structure EvenRead (g h : Aut leechVOA) (X : LWModule (fixedTheory (g*h))) (n : ℕ) where
  original : Sample g n
  put : X.carrier →ₗ[ℂ] original.carrier
  live : ∃ x, put x ≠ 0
  action : ∀ u i x, put (X.isMod.act u i x) = original.twist.YM u.val ((n:ℤ)*i) (put x)

private theorem dual_of_ne {D : Type} [AddCommGroup D] [Module ℂ D] {x : D} (h : x ≠ 0) :
    ∃ f : D →ₗ[ℂ] ℂ, f x = 1 := Module.Projective.exists_dual_eq_one ℂ h

theorem reading (P : RowSum.Ground M) (large : 1<2*n) (ir : ∀ i, (M i).IsIrreducibleLW)
    (E : EvenRead g h (M ((n+1:ℕ) : ZMod (2*n))) n) :
    Nonempty (Reading g h (P.rows large ir) P.old) := by
  let W := fixedTheory (g*h)
  obtain ⟨f,t⟩ := dual_of_ne P.live
  refine ⟨⟨P.supplied large ir,E.original,E.put.comp (get M _),fun u i x => E.action u i _,
    ?_,f.comp ((piHom W 0).comp P.old.q),?_,?_⟩⟩
  · obtain ⟨x,nz⟩ := E.live
    exact ⟨put M _ x,RowSum.Ground.inside _ _,by rw [LinearMap.comp_apply];exact
      (show E.put (put M _ x _) ≠ 0 from by rw [RowSum.same];exact nz)⟩
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,P.old.unit,piHom_of_mem W W.vacuum_mem]
    exact t
  · intro d ne x m
    have a : P.old.q x ∈ W.grading d := by
      change P.base.symm (x 0) ∈ W.grading d
      rw [← P.neutral,P.base.apply_symm_apply]
      exact m 0
    rw [LinearMap.comp_apply,LinearMap.comp_apply,piHom_of_mem_ne W ne.symm a,map_zero]

#print axioms reading
end MonsterRoute.Canonical.Quartic
