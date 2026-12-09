import MirrorLiveValues
import MirrorChannelLine
import VOA.Huang.FusionProductMain

/-! On a complete pointed family, any live arrow realizes the tensor
product. This turns concrete normalization choices into categorical
isomorphisms without a new assumption of simple-current universality. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA VOA.Huang VOA.Huang.FusionUnit VOA.Huang.FusionProduct Channels
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 13000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q N : LWModule U}
    (i : Op P Q N) (live : i ≠ 0) (simple : N.IsIrreducibleLW)
    (forced : Forced P Q N) (line : Spans i)
include live simple forced line

theorem universal_simple (Z : LWModule U) (z : Z.IsIrreducibleLW) :
    UniversalFor i Z.isMod := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have m : v ∈ Submodule.span ℂ {y | ∃ b u x, y = i.1 b u x} := by
      rw [coefficient_span i live simple]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => f.1 w = g.1 w)
      ?_ (by simp) (fun _ _ _ _ a b => by rw [map_add,map_add,a,b])
      (fun c _ _ a => by rw [map_smul,map_smul,a]) m
    rintro _ ⟨b,u,x,rfl⟩
    exact congrArg (fun J : Op P Q Z => J.1 b u x) h
  intro j
  by_cases e : j = 0
  · exact ⟨0,by rw [map_zero,e]⟩
  obtain ⟨b⟩ := forced Z z j e
  let f := b.toLinearEquiv.toLinearMap
  have h : Respects N.isMod Z.isMod f := b.map_act
  have id (T : LWModule U) : Respects T.isMod T.isMod (LinearMap.id) := fun _ _ _ => rfl
  obtain ⟨k,a⟩ := restrict_arrow j.property (id P) (id Q) h b.toLinearEquiv.injective
    (fun _ _ _ => b.toLinearEquiv.surjective _)
  obtain ⟨c,t⟩ := line k
  let g : homSpace N.isMod Z.isMod := ⟨f,h⟩
  refine ⟨c • g,Subtype.ext (funext fun m => LinearMap.ext fun u => LinearMap.ext fun v => ?_)⟩
  have q : f (k.1 m u v) = j.1 m u v := a m u v
  rw [t] at q
  change f (c • i.1 m u v) = _ at q
  rw [map_smul] at q
  exact q

theorem universal (su : StronglyRational U) : IsUniversal i := by
  have fin := PzTensorDecompPBW.finite_Φ_of_stronglyRational_voaPBW su
  obtain ⟨_,R,r,full,_⟩ := AssocConverse.exists_completeIrredundantFamily fin
  intro T _ _ M
  exact universalFor_of_finiteTarget i R (fun j => universal_simple i live simple forced line _ (r j))
    M (finiteTargets_of_stronglyRational su fin R full T M)

#print axioms universal
end MonsterRoute.Reflection.Single.Series
end
