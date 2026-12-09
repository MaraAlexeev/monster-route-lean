import PrimeMirror
import IntegralOrbit

/-! Positivity of an intermediate fixed algebra follows by restriction.
Only a finite grading with opposite products reaching the vacuum is
needed. No classification of the modules of the extension is used. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine.SigmaExist Products Products.Clifford
open Module ZhuTest
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
variable {U F : Obj} {G : Type} [AddCommGroup G] [Fintype G]
    {j : Inclusion U.V F.V}

/-- Positivity needed from the coset description. Every irreducible
lowest module of weight with nonpositive real part is the vacuum. -/
def Positive (F : Obj) : Prop :=
  ∀ M : LWModule F.V, M.isMod.IsIrreducible → M.h.re ≤ 0 →
    ∃ e : M.carrier ≃ₗ[ℂ] F.A, ∀ u k v,
      e (mode (M.isMod.YM u) k v) = F.V.smul u k (e v)

private theorem from_vacuum (simple : F.V.IsSimple) (P : LWModule F.V)
    (ir : P.isMod.IsIrreducible) (v : HasVacuum P) :
    ∃ e : P.carrier ≃ₗ[ℂ] F.A, ∀ u k y,
      e (mode (P.isMod.YM u) k y) = F.V.smul u k (e y) := by
  obtain ⟨x,nx,d⟩ := v
  let T := P.isMod.toWeakModule
  let f := ModuleVacuum.create T x
  have h := ModuleVacuum.intertwines (T := T) d
  have live : f F.V.vacuum = x := (T.act_vacuum (-1) x).trans (by simp)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (simple.2 _ ?_).resolve_right (fun eq => nx (live.symm.trans (eq.ge trivial)))
    intro u y k hy
    exact (h u k y).trans (by rw [show f y = 0 from hy,WeakModule.act_def,map_zero])
  have sur : Function.Surjective f := by
    let S : WeakModule.Submodule' T :=
      { carrier := LinearMap.range f
        act_mem := by
          rintro u k _ ⟨y,rfl⟩
          exact ⟨_,h u k y⟩ }
    exact LinearMap.range_eq_top.mp ((ir.2 S).resolve_left
      (fun eq => nx (eq.le (show x ∈ S.carrier from ⟨_,live⟩))))
  let e := LinearEquiv.ofBijective f ⟨inj,sur⟩
  refine ⟨e.symm,fun u k y => e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact ((h u k (e.symm y)).trans (by rw [show f (e.symm y) = y from e.apply_symm_apply y]; rfl)).symm

theorem positive_extension (u : Positive U) (nz : U.V.vacuum ≠ 0)
    (simple : F.V.IsSimple) (K : Graded j G) : Positive F := by
  intro P ir low
  apply from_vacuum simple P ir
  by_contra no
  let T := P.isMod.toWeakModule
  let E := mode (T.YM F.V.conformalVector) 1
  let B := {a : ℂ | 0 < a.re}
  let H := ⨆ a ∈ B, E.eigenspace a
  have inside (S : Submodule ℂ P.carrier) (s : Atom (Clifford.restrict j P.isMod).toWeakModule S) :
      S ≤ H := by
    have pos : 0 < s.model.h.re := by
      by_contra! small
      obtain ⟨e,act⟩ := u s.model s.simple small
      let x : S := e.symm U.V.vacuum
      have eq : e x = U.V.vacuum := e.apply_symm_apply _
      have n : x.val ≠ 0 := fun z => nz (eq.symm.trans
        ((congrArg e (show x = 0 from Subtype.ext z)).trans (map_zero _)))
      have d : mode (s.model.isMod.YM U.V.conformalVector) 0 x = 0 :=
        e.injective (by rw [act,eq,U.V.smul_vacuum_zero,map_zero])
      apply no
      refine ⟨x.val,n,?_⟩
      rw [← j.conformal]
      exact congrArg S.subtype d
    have all : (⊤ : Submodule ℂ S) ≤ H.comap S.subtype := by
      rw [← s.model.isMod.isInternal.submodule_iSup_eq_top]
      apply iSup_le
      intro a
      by_cases h : s.model.isMod.weight a = ⊥
      · rw [h];exact bot_le
      obtain ⟨k,rfl⟩ := s.model.isLow a h
      have m : s.model.h + k ∈ B := by
        change 0 < (s.model.h + k).re
        rw [Complex.add_re,Complex.natCast_re]
        exact add_pos_of_pos_of_nonneg pos (by positivity)
      intro y hy
      apply (le_iSup₂_of_le _ m le_rfl : E.eigenspace _ ≤ H)
      exact End.mem_eigenspace_iff.mpr (P.isMod.L0_weight _ _ hy)
    exact fun x hx => all (show (⟨x,hx⟩ : S) ∈ (⊤ : Submodule ℂ S) from trivial)
  obtain ⟨S,s⟩ := K.atom P.isMod ir
  obtain ⟨v,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s.2.1
  let R := modeSpan T {v}
  have top : R = ⊤ :=
    (ir.2 ⟨R,fun u k x hx => act_mem_modeSpan T _ u k hx⟩).resolve_left
      (fun eq => n (eq.le (subset_modeSpan T _ rfl)))
  have inc : R ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,k,y,hy,rfl⟩
    have eq : y = v := hy
    subst y
    let f : F.A →ₗ[ℂ] P.carrier :=
      { toFun := fun a => mode (T.YM a) k v
        map_add' := by intro a b;rw [map_add];rfl
        map_smul' := by intro c a;rw [map_smul];rfl }
    suffices (⨆ i, K.part i) ≤ H.comap f from this (show a ∈ ⨆ i, K.part i from K.total.ge trivial)
    exact iSup_le fun i _ h => inside _ ((K.translations P.isMod ir).atom_move i s)
      (K.into P.isMod h k m)
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.realized
  exact n ((Submodule.disjoint_def.mp (E.eigenspaces_iSupIndep.disjoint_biSup
    (show P.h ∉ B from not_lt.mpr low))) x
      (End.mem_eigenspace_iff.mpr (P.isMod.L0_weight _ _ m)) (inc (top.ge trivial)))

#print axioms positive_extension
end MonsterRoute.Canonical.Subdivision
