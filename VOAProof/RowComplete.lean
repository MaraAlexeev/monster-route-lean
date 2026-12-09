import PinnedGrid
import VOA.Huang.PzTensorDecompPBW

/-! Extend an irredundant source row to all ordinary simples. Keep
the given representatives on the nose, including their carriers.
The complement is indexed by a small finite type even though the
quotient of all irreducibles lives one universe higher. -/
noncomputable section
namespace MonsterRoute.Fusion
open VOA VOA.Classification.COne
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

private def cls (M : LWModule U) (ir : M.isMod.IsIrreducible) : Φ U :=
  Quotient.mk (IrrModule.setoid U) {carrier := M.carrier, isMod := M.isMod, irreducible := ir}

private theorem representative (q : Φ U) :
    ∃ (M : LWModule U) (ir : M.isMod.IsIrreducible), cls M ir = q := by
  obtain ⟨N,rfl⟩ := Quotient.exists_rep q
  obtain ⟨h,c⟩ := OrdVModule.exists_hasConformalWeight_of_irreducible N.isMod N.irreducible
  exact ⟨{ carrier := N.carrier, isMod := N.isMod, h := h,
           realized := c.1, isLow := c.2 },N.irreducible,rfl⟩

theorem complete_row {I : Type} [Fintype I] [Zero I] (M : I → LWModule U)
    (nice : Nice U) (ir : ∀ i, (M i).isMod.IsIrreducible)
    (dis : ∀ i j, LWModule.Iso U (M i) (M j) → i = j)
    (vac : Nonempty (ModuleEquiv U (M 0).isMod (adjointModule U))) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (_z : Zero J)
      (L : J → LWModule U) (r : I ↪ J),
      ArrayData L ∧ Positive L ∧ r 0 = 0 ∧ (fun i => L (r i)) = M := by
  have fin : Finite (Φ U) :=
    VOA.Huang.PzTensorDecompPBW.finite_Φ_of_stronglyRational_voaPBW nice.1
  let old := fun i => cls (M i) (ir i)
  let C := {q : Φ U // q ∉ Set.range old}
  let e := (Finite.equivFin C).symm
  choose R simple label using fun k => representative (e k).val
  let J := I ⊕ Fin (Nat.card C)
  let L : J → LWModule U := Sum.elim M R
  let pick : J → Φ U := Sum.elim old (fun k => (e k).val)
  have inj : Function.Injective pick := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (dis i j (Quotient.exact eq))
    · exact ((e j).property ⟨i,eq⟩).elim
    · exact ((e i).property ⟨j,eq.symm⟩).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext eq))
  have onto : Function.Surjective pick := by
    intro q
    by_cases h : q ∈ Set.range old
    · obtain ⟨i,rfl⟩ := h
      exact ⟨Sum.inl i,rfl⟩
    · obtain ⟨k,hk⟩ := e.surjective ⟨q,h⟩
      exact ⟨Sum.inr k,congrArg Subtype.val hk⟩
  have simpL : ∀ j, (L j).isMod.IsIrreducible := by
    rintro (i|k)
    · exact ir i
    · exact simple k
  have matchL (j) : cls (L j) (simpL j) = pick j := by
    cases j with
    | inl => rfl
    | inr k => exact label k
  let : Zero J := ⟨Sum.inl 0⟩
  have a : ArrayData L := by
    refine ⟨simpL,?_,?_⟩
    · intro N h
      obtain ⟨j,f⟩ := onto (cls N h)
      exact ⟨j,Quotient.exact (((matchL j).trans f).symm)⟩
    intro i j iso
    apply inj
    rw [← matchL,← matchL]
    exact Quotient.sound iso
  refine ⟨J,inferInstance,inferInstance,inferInstance,L,⟨Sum.inl,Sum.inl_injective⟩,a,?_,rfl,rfl⟩
  intro i w live le
  by_contra ne
  have empty : IsEmpty (ModuleEquiv U (L i).isMod (adjointModule U)) :=
    ⟨fun f => ne (a.faithful i 0 ⟨f.trans vac.some.symm⟩)⟩
  exact (not_lt_of_ge le) (nice.2 _ _ (simpL i) empty w live)

#print axioms complete_row
end MonsterRoute.Fusion
