import PrimePeriods
import PrimeBoxSimple
import PrimeCanonical

/-! Construct every divisor extension from ordinary arrows with a
projective exchange law. The input can be chosen independently on the
different subgroups or restricted from a single table. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Gluing
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Boxes
variable {n d : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}

abbrev onBox (L : Label n → LWModule U.V) (d : ℕ) :=
  fun i : H n d => L i.val

theorem spectrum (A : BeforeFusion U L) (hd : d ∣ n) : Spectrum (onBox (U:=U) L d) where
  simple i := A.ordinary.simple i.val
  integral i w h := by
    obtain ⟨k,e⟩ := A.ordinary.residue i.val w h
    exact ⟨k,by simpa [isotropic hd i.property] using e⟩
  positive i w h le := Subtype.ext (A.positive _ w h le).1

/-- A simple extension with all its fixed-algebra module embeddings. -/
theorem realize (A : BeforeFusion U L) (hd : d ∣ n)
    (T : Normalized (onBox (U:=U) L d)) (P : Cocycle (H n d) Phase)
    (diag : ∀ i, P.O i i = 0) (e : T.Exchange P) :
    ∃ Y : Obj, Y.V.IsSimple ∧ Nonempty (Presentation U Y L (H n d)) := by
  obtain ⟨c⟩ := normalize_box hd P diag
  let s := spectrum A hd
  exact ⟨pack (T.build s e c),T.simple s e c A.finite.vacuum_ne_zero,
    ⟨⟨T.inclusion s e c,RowSum.put _,fun _ => inj _,fun i u k v => T.old s e c u k i v,span _⟩⟩⟩

def Projective (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ d, d ∣ n → d ≠ n →
    ∃ (T : Normalized (onBox (U:=U) L d)) (P : Cocycle (H n d) Phase),
      (∀ i, P.O i i = 0) ∧ T.Exchange P

theorem divisors (A : BeforeFusion U L) (pr : Projective U L) : Divisors U L := by
  constructor
  intro d hd ne
  obtain ⟨T,P,diag,e⟩ := pr d hd ne
  exact realize A hd T P diag e

def restrict (T : Normalized L) (d : ℕ) : Normalized (onBox (U:=U) L d) where
  unit := T.unit
  act := T.act
  op i j k h := T.op i.val j.val k.val (congrArg Subtype.val h)
  live i := T.live i.val
  left j := T.left j.val
  create i := T.create i.val

def restrictPhase (P : Cocycle (Label n) Phase) (d : ℕ) : Cocycle (H n d) Phase where
  F x y z := P.F x.val y.val z.val
  O x y := P.O x.val y.val
  first x y := P.first x.val y.val
  middle x y := P.middle x.val y.val
  last x y := P.last x.val y.val
  unit x := P.unit x.val
  pent x y z t := P.pent x.val y.val z.val t.val
  right x y z := P.right x.val y.val z.val
  left x y z := P.left x.val y.val z.val

theorem from_grid (T : Normalized L) (P : Cocycle (Label n) Phase)
    (diag : ∀ x, x.1*x.2 = 0 → P.O x x = 0)
    (e : ∀ d, d ∣ n → d ≠ n → (restrict (U:=U) T d).Exchange (restrictPhase P d)) :
    Projective U L :=
  fun d hd ne => ⟨restrict (U:=U) T d,restrictPhase P d,fun i => diag i.val (isotropic hd i.property),e d hd ne⟩

#print axioms realize
#print axioms divisors
#print axioms from_grid
end Boxes

def ProjectiveTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    Nonempty (Sample g n) ∧
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      GeneratorTable (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
      (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
      (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
        Boxes.Projective (pack (fixedTheory g)) L ∧ D n (pack (fixedTheory g)) L)

variable {D : Data}

theorem projective_tables (h : ProjectiveTables D) : GeneratorTables D := by
  intro X g n _ hx adm
  obtain ⟨one,L,t,A,support,boxes⟩ := h X g n hx adm
  refine ⟨one,L,t,A,support,fun z B => ?_⟩
  obtain ⟨pr,extra⟩ := boxes z B
  exact ⟨Boxes.divisors B.toBeforeFusion pr,extra⟩

theorem from_projective {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : CanonicalCovers) (split : ProjectiveTables D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_fixed iso prime (projective_tables split) uniq mirror current

#print axioms from_projective
end MonsterRoute.Canonical.Subdivision
