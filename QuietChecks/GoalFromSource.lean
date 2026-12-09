import GoalFromRows
import RowComplete

/-! The source input does not require a list or even an enumeration
of all irreducibles. Work just on the actual restriction. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Three Products Fractional VOA.Classification.COne
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def SourceAt (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] : Prop :=
  let U := fixedTheory g
  Nice U ∧
  ∃ (M : ZMod n → LWModule U)
    (s : SourceSum (MonsterRoute.Reflection.original g).j M),
    (∀ j, (M j).isMod.IsIrreducible) ∧
    (∀ i j, LWModule.Iso U (M i) (M j) → i = j) ∧
    Nonempty (ModuleEquiv U (M 0).isMod (adjointModule U)) ∧
    (∀ v, g (s.put 1 v) = Fractional.root n • s.put 1 v) ∧
    (∀ j (Y : LWModule U), Y.isMod.IsIrreducible →
      ∀ I : ↥(intertwiningSpace (M 1).isMod (M j).isMod Y.isMod),
        I ≠ 0 → LWModule.Iso U Y (M (j+1)))

theorem SourceAt.ordinary {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    (h : SourceAt X g n) : OrdinaryAt X g n := by
  obtain ⟨nice,M,s,ir,dis,vac,phase,channels⟩ := h
  obtain ⟨J,f,d,z,L,r,a,pos,zero,same⟩ := Fusion.complete_row M nice ir dis vac
  subst M
  refine ⟨nice.1.rational,J,f,d,z,L,r,s,a,pos,zero,phase,?_⟩
  intro j y I nz
  exact a.faithful y _ (channels j _ (a.simple y) I nz)

def SourceInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → 1 < n → orderOf g = n →
    (n.Prime ∧ Positive (pack (fixedTheory g)) ∨ AdmissibleTurn X g n) → SourceAt X g n

open VOA.Moonshine AutMonster in
theorem goal_of_source {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (rows : SourceInputs) (samples : GeneratorSamples)
    (extensions : ExtensionInputs) (huang : FusionInputs) : Goal G := by
  refine goal_of_rows iso ?_ samples extensions huang
  intro X g n _ hx big ord branch
  exact (rows X g n hx big ord branch).ordinary

#print axioms SourceAt.ordinary
#print axioms goal_of_source
end MonsterRoute.Canonical.Subdivision
