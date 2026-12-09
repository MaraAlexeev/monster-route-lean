import PrimeMinimal
import PrimeGenerator
import PrimePowers

/-! Single-generator interface. Supply one primitive ordinary source
map and one actual generator sample per admissible action. No other
source maps, power samples or twisted row information are inputs. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

structure GeneratorTable {X U : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    (I : FixedCopy U.V g) (L : Label n → LWModule U.V) (t : ℕ) : Prop where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  primitive : Nonempty (Generator I L)
  support : GeneratorSupport U L
  lt : t < n
  residue : TypeResidue (U:=U) L t

variable {X U : Obj} {g : Aut X.V} {n t : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

omit [NeZero n] in
/-- Every live outgoing generator channel separates its input label
from any other label mapping to it. This only uses the support rule. -/
theorem GeneratorSupport.separates (h : GeneratorSupport U L)
    (simple : ∀ x, (L x).isMod.IsIrreducible)
    (live : ∀ x, ∃ y, ∃ J : ↥(intertwiningSpace (L (0,1)).isMod (L x).isMod (L y).isMod), J ≠ 0) :
    Distinct U L := by
  rintro x z f act ⟨v,nv⟩
  let T : WeakModule.Submodule' (L z).isMod.toWeakModule :=
    { carrier := LinearMap.range f
      act_mem := by
        rintro u k _ ⟨w,rfl⟩
        exact ⟨_,act u k w⟩ }
  have top : T.carrier = ⊤ := ((simple z).2 T).resolve_left
    (fun e => nv (e.le (show f v ∈ T.carrier from ⟨v,rfl⟩)))
  obtain ⟨y,J,nz⟩ := live z
  obtain ⟨K,eq⟩ := Channels.restrict_arrow J.property
    (show Channels.Respects (L (0,1)).isMod (L (0,1)).isMod LinearMap.id from fun _ _ _ => rfl)
    (show Channels.Respects (L x).isMod (L z).isMod f from act)
    (show Channels.Respects (L y).isMod (L y).isMod LinearMap.id from fun _ _ _ => rfl)
    Function.injective_id (fun _ _ _ => ⟨_,rfl⟩)
  have nk : K ≠ 0 := by
    intro e
    apply nz
    apply Subtype.ext
    funext q
    refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
    obtain ⟨a,rfl⟩ := (show w ∈ LinearMap.range f from top.ge trivial)
    exact (eq q u a).symm.trans (by rw [e];rfl)
  exact add_left_cancel ((h x y K nk).symm.trans (h z y J nz))

theorem GeneratorTable.source (A : GeneratorTable I L t)
    (hx : Good X) (hn : 1 < n) (ord : orderOf g = n) : Nonempty (SourceCover I L) :=
  A.primitive.some.source hx (by rw [← ord,pow_orderOf_eq_one]) hn A.simple A.full A.support

/-- Optional adapter if the same ordinary theorem supplies the prime test. -/
theorem GeneratorTable.cover (A : GeneratorTable I L t)
    (hx : Good X) (hn : 1 < n) (ord : orderOf g = n) : PrimeCover I L t := by
  obtain ⟨B⟩ := A.source hx hn ord
  exact ⟨A.lt,A.simple,A.full,A.residue,B.old⟩

theorem GeneratorTable.distinct (A : GeneratorTable I L 0) (hx : Good X)
    (adm : AdmissibleTurn X g n) (samples : HasSamples (X:=X) g n) : Distinct U L := by
  obtain ⟨B⟩ := A.source hx adm.1 adm.2.1
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  apply A.support.separates A.simple
  rintro ⟨i,j⟩
  by_cases e : i = 0
  · subst i
    exact A.primitive.some.old_outgoing hx per adm.1 A.full A.support j
  have pi : 0 < i.val := Nat.pos_of_ne_zero (fun z => e (by
    rw [← ZMod.natCast_zmod_val i,z,Nat.cast_zero]))
  obtain ⟨s⟩ := samples i.val pi i.val_lt
  obtain ⟨P⟩ := ground_lift s hx per
  obtain ⟨b,nb,⟨R⟩⟩ := (B.read_row hx per A.support adm.1 A.residue.split s P).2 j
  obtain ⟨y,_,live,_⟩ := P.advance hx per B nb R 1
  rw [ZMod.natCast_zmod_val] at live
  exact ⟨y,live⟩

def GeneratorTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    Nonempty (Sample g n) ∧
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      GeneratorTable (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
      (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
      (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
        Divisors (pack (fixedTheory g)) L ∧ D n (pack (fixedTheory g)) L)

variable {D : Data}

theorem generator_tables (h : GeneratorTables D) : BeforeSplit D := by
  intro X g n _ hx adm
  obtain ⟨one,L,t,A,support,boxes⟩ := h X g n hx adm
  obtain ⟨B⟩ := A.source hx adm.1 adm.2.1
  have zero := B.detect hx adm (by rwa [pow_one]) A.support A.lt A.residue
  subst t
  have samples : HasSamples (X:=X) g n := by
    intro i pi lt
    have moving : g^i ≠ 1 := pow_ne_one_of_lt_orderOf pi.ne' (adm.2.1.symm ▸ lt)
    have ready := B.admissible_power hx adm A.support A.residue.split moving
    let _ : NeZero (orderOf (g^i)) := ⟨(lt_trans zero_lt_one ready.1).ne'⟩
    obtain ⟨s⟩ := (h X (g^i) _ hx ready).1
    obtain ⟨a,_⟩ := pad_sample (NeZero.pos n)
      (show orderOf (g^i) ∣ n by rw [← adm.2.1];exact orderOf_pow_dvd _)
      (pow_orderOf_eq_one _) s
    exact ⟨a⟩
  exact ⟨samples,L,0,⟨⟨⟨B,A.distinct hx adm samples⟩,A.lt,A.residue,A.support⟩⟩,support,boxes⟩

theorem from_generators {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeCovers) (split : GeneratorTables D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_covers iso prime (generator_tables split) uniq mirror current

#print axioms GeneratorSupport.separates
#print axioms GeneratorTable.distinct
#print axioms GeneratorTable.cover
#print axioms generator_tables
#print axioms from_generators
end MonsterRoute.Canonical.Subdivision
