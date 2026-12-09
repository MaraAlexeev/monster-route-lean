import LogPoints
import LogImages
import VOA.Modules.LogModuleCategory
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Idempotents.Basic

/-! Balancedness and splitting idempotents in the actual category of
finitely generated logarithmic modules. These use only single vectors,
ranges and quotients. No rationality assumption is involved. -/
noncomputable section
namespace MonsterRoute.LogRestriction
open VOA VOA.LogTensor CategoryTheory
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {N T : LogModuleCat V}

def rangeOf (f : N ⟶ T) : WeakModule.Submodule' T.act.toWeakModule where
  carrier := LinearMap.range f.1
  act_mem := by
    rintro u k _ ⟨x,rfl⟩
    exact ⟨_,f.2 u k x⟩

theorem epic {X Y : LogModuleCat V} (f : X ⟶ Y) (sur : Function.Surjective f.1) :
    Epi f := by
  constructor
  intro T a b h
  apply LogModuleCat.hom_ext
  intro y
  obtain ⟨x,rfl⟩ := sur y
  exact congrArg (fun k : X ⟶ T => k.1 x) h

theorem nontrivial_of_id (live : 𝟙 N ≠ 0) : Nontrivial N := by
  rcases subsingleton_or_nontrivial N with sub | nt
  · exact (live (LogModuleCat.hom_ext (fun _ => @Subsingleton.elim N sub _ _))).elim
  exact nt

theorem surjective (f : N ⟶ T) [Epi f] : Function.Surjective f.1 := by
  let P := rangeOf f
  let Q := LogModuleCat.of (quotient T.act P) (quotient_generated T.act P T.finiteGeneration)
  let q : T ⟶ Q := ⟨P.carrier.mkQ,fun u k x =>
    (T.act.toWeakModule.quotient_act_mk P u k x).symm⟩
  have z : q = 0 := by
    apply (cancel_epi f).mp
    apply LogModuleCat.hom_ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero P.carrier).mpr (show f.1 x ∈ P.carrier from ⟨x,rfl⟩)
  intro y
  have eq : q.1 y = 0 := by rw [z]; rfl
  exact (Submodule.Quotient.mk_eq_zero P.carrier).mp eq

theorem injective (f : N ⟶ T) [Mono f] : Function.Injective f.1 := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  let K : WeakModule.Submodule' N.act.toWeakModule :=
    { carrier := LinearMap.ker f.1
      act_mem := by
        intro u k y hy
        change f.1 (mode (N.act.YM u) k y) = 0
        rw [f.2,show f.1 y = 0 from hy,map_zero] }
  let X := LogModuleCat.of (sub N.act (point N.act x)) (point_generated N.act x)
  let r : X ⟶ N := ⟨(point N.act x).carrier.subtype,fun _ _ _ => rfl⟩
  have z : r = 0 := by
    apply (cancel_mono f).mp
    rw [Limits.zero_comp]
    apply LogModuleCat.hom_ext
    intro y
    exact y.property K hx
  have h : r.1 (marked N.act x) = 0 := by rw [z]; rfl
  exact h

theorem balanced (V : VertexOperatorAlgebra A) : Balanced (LogModuleCat V) := by
  constructor
  intro N T f _ _
  let e := LinearEquiv.ofBijective f.1 ⟨injective f,surjective f⟩
  let g : T ⟶ N := ⟨e.symm.toLinearMap,by
    intro u k y
    apply e.injective
    change e (e.symm _) = f.1 (mode (N.act.YM u) k (e.symm y))
    rw [e.apply_symm_apply,f.2,show f.1 (e.symm y) = y from e.apply_symm_apply y]⟩
  exact ⟨⟨g,LogModuleCat.hom_ext (fun x => e.symm_apply_apply x),
    LogModuleCat.hom_ext (fun y => e.apply_symm_apply y)⟩⟩

theorem complete (V : VertexOperatorAlgebra A) : IsIdempotentComplete (LogModuleCat V) := by
  constructor
  intro N p hp
  let P := rangeOf p
  let q := p.1.rangeRestrict
  have fg : FinGen (sub N.act P).toWeakModule := by
    apply generators q (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) _ N.finiteGeneration
    exact fun u k x => Subtype.ext (p.2 u k x)
  let X := LogModuleCat.of (sub N.act P) fg
  let i : X ⟶ N := ⟨P.carrier.subtype,fun _ _ _ => rfl⟩
  let r : N ⟶ X := ⟨q,fun u k x => Subtype.ext (p.2 u k x)⟩
  refine ⟨X,i,r,?_,LogModuleCat.hom_ext (fun _ => rfl)⟩
  apply LogModuleCat.hom_ext
  rintro ⟨_,x,rfl⟩
  apply Subtype.ext
  exact congrArg (fun t : N ⟶ N => t.1 x) hp

#print axioms epic
#print axioms nontrivial_of_id
#print axioms balanced
#print axioms complete
end MonsterRoute.LogRestriction
