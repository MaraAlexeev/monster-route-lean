import VOA.Classification.COne.LatticeRational2
import VOA.Modules.StronglyRational
import VOA.Modules.RationalityLattice

/-! A sufficient condition for both module properties. The copies of
the adjoint module need only span. In particular no direct decomposition,
choice of complements or classification of ordinary modules is assumed. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.VertexOperatorAlgebra VOA.Classification.COne Module
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A}

def Intertwines (T : WeakModule V M) (f : A →ₗ[ℂ] M) : Prop :=
  ∀ x i y, f (V.smul x i y) = T.act x i (f y)

def Copies (V : VertexOperatorAlgebra A) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (N : AdmissibleModule V M)
    (S : Submodule ℂ M), (∀ f, Intertwines N.toWeakModule f → LinearMap.range f ≤ S) → S = ⊤

namespace Intertwines
variable {T : WeakModule V M} {f : A →ₗ[ℂ] M} (h : Intertwines T f)

def image (h : Intertwines T f) : WeakModule.Submodule' T where
  carrier := LinearMap.range f
  act_mem := by
    rintro x i _ ⟨y,rfl⟩
    exact ⟨_,h x i y⟩

include h in
theorem pre (simple : V.IsSimple) (P : WeakModule.Submodule' T) :
    P.carrier.comap f = ⊥ ∨ P.carrier.comap f = ⊤ := by
  apply simple.2
  intro x y n hy
  change f (V.smul x n y) ∈ P.carrier
  rw [h x n y]
  exact P.act_mem x n hy

include h in
theorem injective (simple : V.IsSimple) (ne : LinearMap.range f ≠ ⊥) : Function.Injective f := by
  have a : LinearMap.ker f = ⊥ ∨ LinearMap.ker f = ⊤ :=
    h.pre simple ⟨⊥,by
      intro x n y hy
      change y = 0 at hy
      subst y
      exact map_zero _⟩
  apply LinearMap.ker_eq_bot.mp
  exact a.resolve_right fun k => ne (LinearMap.range_eq_bot.mpr (LinearMap.ker_eq_top.mp k))

theorem atom (simple : V.IsSimple) (ne : LinearMap.range f ≠ ⊥) : IsSimpleSub T h.image := by
  refine ⟨ne,fun P sub => ?_⟩
  rcases h.pre simple P with z|a
  · left
    apply bot_unique
    intro x hx
    obtain ⟨y,rfl⟩ := sub hx
    have m : y ∈ P.carrier.comap f := hx
    rw [z,Submodule.mem_bot] at m
    rw [m,map_zero]
    exact Submodule.zero_mem _
  · right
    refine le_antisymm sub ?_
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ P.carrier.comap f by rw [a]; trivial)
end Intertwines

namespace Copies
variable (simple : V.IsSimple) (copies : Copies V)
include simple copies

theorem rational : AdmissiblyRational V := by
  intro M _ _ N
  apply exists_isCompl_of_sum_simple
  intro x
  suffices (⨆ (P : WeakModule.Submodule' N.toWeakModule)
      (_ : IsSimpleSub N.toWeakModule P), P.carrier) = ⊤ by rw [this]; trivial
  apply copies N
  intro f h
  by_cases z : LinearMap.range f = ⊥
  · rw [z]; exact bot_le
  exact le_iSup₂_of_le h.image (h.atom simple z) le_rfl

theorem irreducible (N : AdmissibleModule V M) (irr : N.IsIrreducible) :
    ∃ e : A ≃ₗ[ℂ] M, Intertwines N.toWeakModule e.toLinearMap := by
  have : Nontrivial M := irr.1
  have ex : ∃ f, Intertwines N.toWeakModule f ∧ LinearMap.range f ≠ ⊥ := by
    by_contra! all
    exact bot_ne_top (copies N ⊥ (fun f h => (all f h).le))
  obtain ⟨f,h,ne⟩ := ex
  have onto : LinearMap.range f = ⊤ := (irr.2 h.image).resolve_left ne
  exact ⟨LinearEquiv.ofBijective f ⟨h.injective simple ne,LinearMap.range_eq_top.mp onto⟩,h⟩

theorem ordinary : GannonAdmissibleIsOrdinary V := by
  intro M _ _ N irr
  obtain ⟨e,h⟩ := copies.irreducible simple N irr
  let D := adjointModule V
  refine ⟨{ N.toWeakModule with
    weight := fun a => (D.weight a).map e.toLinearMap
    isInternal := ?_
    L0_weight := ?_
    finrank := ?_
    boundedBelow := ?_ },rfl⟩
  · apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    obtain ⟨u,v⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp D.isInternal
    exact ⟨e.toLinearMap.iSupIndep_map e.injective u,by rw [← Submodule.map_iSup,v,
      Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]⟩
  · rintro a _ ⟨x,hx,rfl⟩
    have t := h V.conformalVector 1 x
    have q : V.smul V.conformalVector 1 x = a • x := D.L0_weight a x hx
    rw [q,map_smul] at t
    exact t.symm
  · intro a
    have := D.finrank a
    infer_instance
  · obtain ⟨b,hb⟩ := D.boundedBelow
    exact ⟨b,fun a ne => hb a (fun z => ne (by rw [z,Submodule.map_bot]))⟩

theorem holomorphic : Holomorphic V := by
  let J : IrrModule V := ⟨A,adjointModule V,(isSimple_iff_adjointModule_isIrreducible V).mp simple⟩
  let j : Φ V := Quotient.mk (IrrModule.setoid V) J
  have eq (x : Φ V) : j = x := by
    refine Quotient.inductionOn x (fun X => ?_)
    obtain ⟨l,n,d,a⟩ := X.isMod.hasAdmissibleRefinement
    let T : AdmissibleModule V X.carrier := ⟨X.isMod.toWeakModule,l,n,d,a⟩
    obtain ⟨e,h⟩ := copies.irreducible simple T X.irreducible
    exact Quotient.sound (show IrrModule.Iso V J X from ⟨⟨e,h⟩⟩)
  let : Unique (Φ V) := ⟨⟨j⟩,fun x => (eq x).symm⟩
  exact ⟨⟨fun N => N.isCompletelyReducible_of_admissiblyRational (copies.rational simple),
    inferInstance,copies.ordinary simple⟩,Nat.card_unique⟩

end Copies
#print axioms Copies.rational
#print axioms Copies.holomorphic
end MonsterRoute.Canonical
