import GradedRestriction
import VOA.Modules.OrdSubmodule

/-! Realized lowest weights on the simple fixed summands are obtained
from the ordinary grading of the ambient module. -/
noncomputable section
namespace MonsterRoute.Products.Clifford
open VOA VOA.VertexOperatorAlgebra Module Canonical.ZhuTest
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A D : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup D] [Module ℂ D]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra D}
    {j : Inclusion W V} {P : LWModule V} {S : Submodule ℂ P.carrier}

namespace Atom
variable (h : Atom (restrict j P.isMod).toWeakModule S)

def invariant : WeakModule.Submodule' (restrict j P.isMod).toWeakModule := ⟨S,h.1⟩

def ordinary : OrdVModule W S := (restrict j P.isMod).submodule h.invariant

theorem lowest : ∃ w, IsLowestWeight h.ordinary w ∧ h.ordinary.weight w ≠ ⊥ := by
  classical
  have live : ∃ w, h.ordinary.weight w ≠ ⊥ := by
    by_contra! z
    obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2.1
    have t : (⊤ : Submodule ℂ S) ≤ ⊥ := by
      rw [← h.ordinary.isInternal.submodule_iSup_eq_top]
      exact iSup_le fun w => (z w).le
    exact n (congrArg Subtype.val (show (⟨x,m⟩ : S) = 0 from t trivial))
  have coset (w) (m : h.ordinary.weight w ≠ ⊥) : ∃ n : ℕ, w = P.h+n := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m
    exact P.isLow w (fun z => nx (Subtype.ext (z.le (show x.val ∈ P.isMod.weight w from hx))))
  have ex : ∃ n : ℕ, h.ordinary.weight (P.h+n) ≠ ⊥ := by
    obtain ⟨w,m⟩ := live
    obtain ⟨n,rfl⟩ := coset w m
    exact ⟨n,m⟩
  refine ⟨_,fun w m => ?_,Nat.find_spec ex⟩
  obtain ⟨n,rfl⟩ := coset w m
  refine ⟨n-Nat.find ex,?_⟩
  rw [Nat.cast_sub (Nat.find_min' ex m)]
  ring

def model : LWModule W where
  carrier := S
  isMod := h.ordinary
  h := h.lowest.choose
  isLow := h.lowest.choose_spec.1
  realized := h.lowest.choose_spec.2

theorem simple : h.model.IsIrreducibleLW := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr h.2.1,fun U => or_iff_not_imp_left.mpr (fun nz => top_unique ?_)⟩
  let R := U.carrier.map S.subtype
  have r : closed (restrict j P.isMod).toWeakModule R := by
    rintro u k _ ⟨x,m,rfl⟩
    exact ⟨_,U.act_mem u k m,rfl⟩
  have n : R ≠ ⊥ := by
    obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact fun z => nx (Subtype.ext (z.le (show x.val ∈ R from ⟨x,m,rfl⟩)))
  have l : R ≤ S := by rintro _ ⟨x,_,rfl⟩;exact x.property
  intro x _
  obtain ⟨y,m,e⟩ := h.2.2 R r l n x.property
  exact (show y=x from Subtype.ext e) ▸ m

#print axioms simple
end Atom
end MonsterRoute.Products.Clifford
