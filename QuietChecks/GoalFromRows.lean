import CanonicalGoal
import RowActual
import CyclicDescent

/-! Replace the full preliminary tables and split support by data
on the horizontal source row alone. The remaining existence problems
are explicit, including the generator twisted sample. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.Moonshine AutMonster Three Products Fractional
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def OrdinaryAt (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n] : Prop :=
    AdmissiblyRational (fixedTheory g) ∧
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (_z : Zero J)
      (L : J → LWModule (fixedTheory g)) (r : ZMod n ↪ J)
      (s : SourceSum (MonsterRoute.Reflection.original g).j (fun j => L (r j))),
      Fusion.ArrayData L ∧ Fusion.Positive L ∧ r 0 = 0 ∧
      (∀ v, g (s.put 1 v) = Fractional.root n • s.put 1 v) ∧ Fusion.Horizontal L r

def OrdinaryInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → 1 < n → orderOf g = n →
    (n.Prime ∧ Positive (pack (fixedTheory g)) ∨ AdmissibleTurn X g n) → OrdinaryAt X g n

def GeneratorSamples : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    Nonempty (Sample g n)

/-- Only at type zero on an admissible action. The same split family
is used for the divisor extensions and the single ordinary coset. -/
def ExtensionInputs : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    AdmissiblyRational (fixedTheory g) →
    ∀ L : Label n → LWModule (fixedTheory g),
      GeneratorTable (U := pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L 0 →
      BeforeExtension (pack (fixedTheory g)) L →
      Divisors (pack (fixedTheory g)) L ∧
        ((pack (fixedTheory g)).quiet →
          (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥ →
            OneCoset (U := pack (fixedTheory g)) L)

def FusionInputs : Prop :=
  ∀ (U : Obj) (J : Type) [Fintype J] [DecidableEq J] [Zero J], Fusion.RowHuang U.V J

private theorem source_generator {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    {J : Type} {L : J → LWModule (fixedTheory g)} {r : ZMod n ↪ J}
    (s : SourceSum (MonsterRoute.Reflection.original g).j (fun j => L (r j)))
    (phase : ∀ v, g (s.put 1 v) = Fractional.root n • s.put 1 v)
    (b : Label n ≃ J) (line : b (0,1) = r 1) :
    Nonempty (Generator (U := pack (fixedTheory g)) (MonsterRoute.Reflection.original g)
      (fun x => L (b x))) := by
  have inj : Function.Injective (s.put 1) := Function.LeftInverse.injective (s.same 1)
  have h : ∃ f : (L (b (0,1))).carrier →ₗ[ℂ] X.A, Function.Injective f ∧
      (∀ u k v, f (mode ((L (b (0,1))).isMod.YM u) k v) =
        X.V.smul ((MonsterRoute.Reflection.original g).j.f u) k (f v)) ∧
      ∀ v, g (f v) = Fractional.root n • f v := by
    rw [line]
    exact ⟨s.put 1,inj,s.act 1,phase⟩
  obtain ⟨f,inj,act,p⟩ := h
  exact ⟨⟨f,inj,act,p⟩⟩

/-- Independent of any eventual use of the table, including the
local sign tests that can narrow the scope of subdivision. -/
theorem ordinary_table {X : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    (hx : Good X) (ord : orderOf g = n) (row : OrdinaryAt X g n) (huang : FusionInputs) :
    AdmissiblyRational (fixedTheory g) ∧
      ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
        GeneratorTable (U := pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
        (t = 0 → FusionSupport (pack (fixedTheory g)) L) := by
  obtain ⟨rat,J,f,d,z,L,r,s,a,pos,zero,phase,support⟩ := row
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have sr : StronglyRational (fixedTheory g) :=
    ⟨CyclicFinite.strong_copy (MonsterRoute.Reflection.original g)
      hx.2.1.toStronglyFinite (NeZero.pos n) per,rat⟩
  obtain ⟨b,t,lt,line,gen,res,split⟩ :=
    Fusion.actual_table a sr pos (huang (pack (fixedTheory g)) J) r zero s hx.2.1 hx.2.2 support
  have table : GeneratorTable (U := pack (fixedTheory g)) (MonsterRoute.Reflection.original g)
      (fun x => L (b x)) t := by
    refine ⟨fun x => a.simple _,?_,source_generator s phase b (line 1),gen,lt,res⟩
    intro M ir
    obtain ⟨x,h⟩ := a.full M ir
    refine ⟨b.symm x,?_⟩
    change LWModule.Iso (fixedTheory g) M (L (b (b.symm x)))
    rw [b.apply_symm_apply]
    exact h
  exact ⟨rat,_,t,table,split⟩

theorem tables_of_rows (rows : OrdinaryInputs) (samples : GeneratorSamples)
    (extensions : ExtensionInputs) (huang : FusionInputs) : CanonicalTables LocalData := by
  intro X g n _ hx big ord branch
  obtain ⟨rat,L,t,table,split⟩ := ordinary_table hx ord (rows X g n hx big ord branch) huang
  refine ⟨L,t,table,fun adm => ⟨samples X g n hx adm,fun eq _ => split eq,?_⟩⟩
  intro eq ready
  subst t
  obtain ⟨boxes,coset⟩ := extensions X g n hx adm rat _ table ready
  exact ⟨boxes,rat,coset⟩

theorem goal_of_rows {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (rows : OrdinaryInputs) (samples : GeneratorSamples)
    (extensions : ExtensionInputs) (huang : FusionInputs) : Goal G :=
  local_goal iso (tables_of_rows rows samples extensions huang)
    (fun n _ U => (huang U (Label n)).huang)

#print axioms ordinary_table
#print axioms tables_of_rows
#print axioms goal_of_rows
end MonsterRoute.Canonical.Subdivision
