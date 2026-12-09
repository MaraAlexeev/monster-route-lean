import PrimeCanonical
import VOA.Modularity.LowestWeightExistence

/-! In a completely reducible ordinary module every vector is detected
by a projection to a simple summand. A nonzero morphism is detected
on a simple submodule. We only need these two pointwise assertions. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
open ZhuTest

variable {n : ℕ} {U : Obj} {L : Label n → LWModule U.V}
    {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {T : OrdVModule U.V M} {R : OrdVModule U.V N}

theorem project_respects (P Q : WeakModule.Submodule' T.toWeakModule)
    (c : IsCompl P.carrier Q.carrier) :
    Channels.Respects T (T.submodule P) (P.carrier.projectionOnto Q.carrier c) := by
  intro u k x
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ P.carrier ⊔ Q.carrier by rw [c.sup_eq_top];trivial)
  let f := P.carrier.projectionOnto Q.carrier c
  have e (v) (h : v ∈ P.carrier) : f v = ⟨v,h⟩ :=
    Submodule.projectionOnto_apply_left c ⟨v,h⟩
  have z (v) (h : v ∈ Q.carrier) : f v = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff c).mpr h
  change f (mode (T.YM u) k (p+q)) = mode ((T.submodule P).YM u) k (f (p+q))
  rw [map_add,map_add,map_add,e p hp,z q hq,e (mode (T.YM u) k p) (P.act_mem u k hp),z (mode (T.YM u) k q) (Q.act_mem u k hq),
    add_zero,add_zero]
  rfl

theorem simple_projection (su : StronglyRational U.V) (T : OrdVModule U.V M)
    (x : M) (nx : x ≠ 0) :
    ∃ (P : WeakModule.Submodule' T.toWeakModule) (f : M →ₗ[ℂ] P.carrier),
      (T.submodule P).IsIrreducible ∧ Channels.Respects T (T.submodule P) f ∧ f x ≠ 0 := by
  obtain ⟨B,stable,out,max⟩ := avoid T.toWeakModule x nx
  let Q : WeakModule.Submodule' T.toWeakModule := ⟨B,stable⟩
  obtain ⟨P,c⟩ := T.isCompletelyReducible_of_admissiblyRational su.rational Q
  let f := P.carrier.projectionOnto Q.carrier c.symm
  have act := project_respects (T:=T) P Q c.symm
  have zero (y) : f y = 0 ↔ y ∈ B := Submodule.projectionOnto_apply_eq_zero_iff c.symm
  have nz : f x ≠ 0 := fun h => out ((zero _).mp h)
  have common (K : WeakModule.Submodule' (T.submodule P).toWeakModule)
      (ne : K.carrier ≠ ⊥) : f x ∈ K.carrier := by
    by_contra no
    let S := K.carrier.comap f
    have sc : closed T.toWeakModule S := by
      intro u k y hy
      change f (mode (T.YM u) k y) ∈ K.carrier
      rw [act u k]
      exact K.act_mem u k hy
    have sub := max S sc no (fun y h => show f y ∈ K.carrier by rw [(zero y).mpr h];exact zero_mem _)
    apply ne
    apply bot_unique
    intro y hy
    have left : f y.val = y := Submodule.projectionOnto_apply_left c.symm y
    exact left.symm.trans ((zero _).mpr (sub (show f y.val ∈ K.carrier by rwa [left])))
  refine ⟨P,f,⟨⟨f x,0,nz⟩,fun K => ?_⟩,act,nz⟩
  obtain ⟨H,d⟩ := (T.submodule P).isCompletelyReducible_of_admissiblyRational su.rational K
  by_cases k : K.carrier = ⊥
  · exact Or.inl k
  by_cases h : H.carrier = ⊥
  · exact Or.inr (by simpa [h] using d.sup_eq_top)
  exact (nz (d.inf_eq_bot.le (show f x ∈ K.carrier ⊓ H.carrier from ⟨common K k,common H h⟩))).elim

theorem Ordinary.retract (ord : Ordinary U L) (su : StronglyRational U.V)
    (T : OrdVModule U.V M) (x : M) (nx : x ≠ 0) :
    ∃ (i : Label n) (f : M →ₗ[ℂ] (L i).carrier) (g : (L i).carrier →ₗ[ℂ] M),
      Channels.Respects T (L i).isMod f ∧ f x ≠ 0 ∧
      Channels.Respects (L i).isMod T g ∧ Function.Injective g := by
  obtain ⟨P,p,ir,act,nz⟩ := simple_projection (U:=U) su T x nx
  obtain ⟨w,low,live⟩ := (T.submodule P).exists_isLowestWeight_of_irreducible ir
  let A : LWModule U.V := {carrier := P.carrier,isMod := T.submodule P,h := w,isLow := low,realized := live}
  obtain ⟨i,⟨e⟩⟩ := ord.full A ir
  refine ⟨i,e.toLinearEquiv.toLinearMap.comp p,
    P.carrier.subtype.comp e.symm.toLinearEquiv.toLinearMap,?_,?_,?_,
    P.carrier.subtype_injective.comp e.symm.toLinearEquiv.injective⟩
  · intro u k y
    exact (congrArg e.toLinearEquiv (act u k y)).trans (e.map_act u k _)
  · exact fun h => nz (e.toLinearEquiv.injective (h.trans (map_zero _).symm))
  · intro u k v
    exact congrArg P.carrier.subtype (e.symm.map_act u k v)

theorem Ordinary.project (ord : Ordinary U L) (su : StronglyRational U.V)
    (T : OrdVModule U.V M) (x : M) (nx : x ≠ 0) :
    ∃ (i : Label n) (f : M →ₗ[ℂ] (L i).carrier), Channels.Respects T (L i).isMod f ∧ f x ≠ 0 := by
  obtain ⟨i,f,_,act,nz,_⟩ := ord.retract su T x nx
  exact ⟨i,f,act,nz⟩

theorem Ordinary.detect (ord : Ordinary U L) (su : StronglyRational U.V)
    (f : M →ₗ[ℂ] N) (act : Channels.Respects T R f) (live : ∃ x, f x ≠ 0) :
    ∃ (i : Label n) (g : (L i).carrier →ₗ[ℂ] M), Channels.Respects (L i).isMod T g ∧
      Function.Injective g ∧ ∃ x, f (g x) ≠ 0 := by
  let K : WeakModule.Submodule' T.toWeakModule :=
    { carrier := LinearMap.ker f
      act_mem := fun u k {y} h => show f (mode (T.YM u) k y) = 0 by
        rw [act u k,show f y = 0 from h,map_zero] }
  obtain ⟨P,c⟩ := T.isCompletelyReducible_of_admissiblyRational su.rational K
  have ne : P.carrier ≠ ⊥ := by
    intro z
    obtain ⟨x,nx⟩ := live
    exact nx ((show K.carrier = ⊤ by simpa [z] using c.sup_eq_top).ge
      (show x ∈ (⊤ : Submodule ℂ M) from trivial))
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,_,g,_,_,a,inj⟩ := ord.retract su (T.submodule P) ⟨v,hv⟩
    (fun h => nv (congrArg Subtype.val h))
  refine ⟨i,P.carrier.subtype.comp g,fun u k y => congrArg P.carrier.subtype (a u k y),
    P.carrier.subtype_injective.comp inj,?_⟩
  obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (L i).realized
  refine ⟨x,fun h => nx (inj ((Subtype.ext ?_).trans (map_zero _).symm))⟩
  exact c.inf_eq_bot.le (show (g x).val ∈ K.carrier ⊓ P.carrier from ⟨h,(g x).property⟩)

#print axioms Ordinary.detect
#print axioms Ordinary.project
end MonsterRoute.Canonical.Subdivision
