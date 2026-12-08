import SingleProducts
import FiniteClifford

/-! For a finite abelian extension, acting by all modes of a phase
translates submodules over the neutral algebra. The inverse uses
only that opposite products span the vacuum. -/
noncomputable section
namespace MonsterRoute.Products.Clifford
open VOA VOA.VertexOperatorAlgebra Module Canonical.ZhuTest
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {A D M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup G]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra D}
    {j : Inclusion W V} (T : OrdVModule V M)

def restrict (j : Inclusion W V) (T : OrdVModule V M) : OrdVModule W M where
  YM := T.YM.comp j.f
  vacuum_YM := by rw [LinearMap.comp_apply,j.hom.map_vacuum,T.vacuum_YM]
  truncation := fun _ _ => T.truncation _ _
  jacobi := by
    intro u v x l m n
    simp only [LinearMap.comp_apply,j.hom.map_smul]
    exact T.jacobi _ _ _ _ _ _
  weight := T.weight
  isInternal := T.isInternal
  L0_weight := by
    intro a x hx
    rw [LinearMap.comp_apply,j.conformal]
    exact T.L0_weight a x hx
  finrank := T.finrank
  boundedBelow := T.boundedBelow

structure Graded (j : Inclusion W V) (G : Type) [AddCommGroup G] where
  part : G → Submodule ℂ A
  total : (⨆ i, part i) = ⊤
  base : part 0 = LinearMap.range j.f
  mul : ∀ i k u, u ∈ part i → ∀ v, v ∈ part k → ∀ l, V.smul u l v ∈ part (i+k)
  opposite : ∀ i (S : Submodule ℂ A), (∀ u ∈ part (-i), ∀ v ∈ part i, ∀ l, V.smul u l v ∈ S) → V.vacuum ∈ S

namespace Graded
variable (P : Graded j G)

def move (i : G) (S : Submodule ℂ M) : Submodule ℂ M :=
  Submodule.span ℂ {y | ∃ u ∈ P.part i, ∃ k x, x ∈ S ∧ y = T.act u k x}

theorem into {i : G} {S : Submodule ℂ M} {u x} (h : u ∈ P.part i) (k) (m : x ∈ S) :
    T.act u k x ∈ P.move T i S := Submodule.subset_span ⟨u,h,k,x,m,rfl⟩

theorem mono (i : G) : Monotone (P.move T i) := by
  intro S U e
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_,m,k,_,t,rfl⟩
  exact P.into T m k (e t)

theorem bot (i : G) : P.move T i ⊥ = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨u,_,k,x,h,rfl⟩
  rw [show x=0 from h,WeakModule.act_def,map_zero]
  exact zero_mem _

theorem neutral {S} (h : closed (restrict j T).toWeakModule S) : P.move T 0 S ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,m,k,x,t,rfl⟩
  rw [P.base] at m
  obtain ⟨v,rfl⟩ := m
  exact h v k x t

theorem pairs (i b : G) (S) : P.move T i (P.move T b S) ≤ P.move T (i+b) S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,hu,k,x,m,rfl⟩
  change x ∈ (P.move T (i+b) S).comap (mode (T.YM u) k)
  suffices P.move T b S ≤ (P.move T (i+b) S).comap (mode (T.YM u) k) from this m
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v,hv,l,y,t,rfl⟩
  exact product_of_iterate T u v y _ (fun p q => P.into T (P.mul i b _ hu _ hv p) q t) k l

theorem stable (i : G) (S) : closed (restrict j T).toWeakModule (P.move T i S) := by
  intro u k x h
  have m := P.pairs T 0 i S (P.into T (show j.f u ∈ P.part 0 by rw [P.base];exact ⟨u,rfl⟩) k h)
  rw [zero_add] at m
  exact m

theorem undo (i : G) (S) (h : closed (restrict j T).toWeakModule S) :
    P.move T (-i) (P.move T i S) = S := by
  refine le_antisymm ((P.pairs T _ _ S).trans (by rw [neg_add_cancel];exact P.neutral T h)) ?_
  intro x hx
  let f : A →ₗ[ℂ] M :=
    { toFun := fun v => mode (T.YM v) (-1) x
      map_add' := by intro u v;rw [map_add];rfl
      map_smul' := by intro c u;rw [map_smul];rfl }
  have m := P.opposite i ((P.move T (-i) (P.move T i S)).comap f)
    (fun u hu v hv l => iterate_of_product T u v x _
      (fun p q => P.into T hu p (P.into T hv q hx)) l (-1))
  change mode (T.YM V.vacuum) (-1) x ∈ P.move T (-i) (P.move T i S) at m
  simpa [T.vacuum_YM] using m

def translations (ir : T.IsIrreducible) : Translations (restrict j T).toWeakModule G where
  move := P.move T
  mono := P.mono T
  closed_move := fun i S _ => P.stable T i S
  undo := P.undo T
  bot := P.bot T
  core := by
    intro S h n
    let K := ⨅ i, P.move T i S
    have stable : ∀ u l x, x ∈ K → T.act u l x ∈ K := by
      intro u l x hx
      let f : A →ₗ[ℂ] M :=
        { toFun := fun v => mode (T.YM v) l x
          map_add' := by intro v w;rw [map_add];rfl
          map_smul' := by intro c v;rw [map_smul];rfl }
      suffices (⨆ i, P.part i) ≤ K.comap f from this (P.total.ge trivial)
      refine iSup_le fun i v hv => (Submodule.mem_iInf (fun i => P.move T i S)).mpr fun b => ?_
      have m := P.pairs T i (b-i) S (P.into T hv l ((Submodule.mem_iInf (fun i => P.move T i S)).mp hx (b-i)))
      rwa [add_comm i,sub_add_cancel] at m
    exact (ir.2 ⟨K,fun u k _ => stable u k _⟩).resolve_right
      (fun z => n (top_unique (z.ge.trans ((iInf_le _ 0).trans (P.neutral T h)))))

include P in
theorem atom [Fintype G] (ir : T.IsIrreducible) : ∃ S, Atom (restrict j T).toWeakModule S :=
  let _ := ir.1
  (P.translations T ir).atom

#print axioms atom
end Graded
end MonsterRoute.Products.Clifford
