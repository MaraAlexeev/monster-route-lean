import PrimeDiagonal

/-! No diagonal or divisor extension is assumed. The ordinary input
consists of normalized arrows, their scalar comparisons and projective
exchange on the integral boxes. The same resulting diagonal identity
can feed the extra mirror data before the vertical copy is available. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
open Gluing

structure Comparisons (D : Data) (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V) where
  T : Boxes.Normalized L
  P : Cocycle (Label n) Phase
  tests : SkewTests U L P
  exchange : ∀ d, d ∣ n → d ≠ n →
    (Boxes.restrict (U:=U) T d).Exchange (Boxes.restrictPhase P d)
  extra : (∀ x, x.1*x.2 = 0 → P.O x x = 0) → D n U L

def CoherentTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n → Needed X g n →
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      GeneratorTable (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
      (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
      (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
        AdmissiblyRational (fixedTheory g) ∧
        Nonempty (Comparisons D n (pack (fixedTheory g)) L))

variable {D : Data}

theorem Comparisons.build {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    (C : Comparisons D n U L) (b : BeforeExtension U L) (su : StronglyRational U.V)
    (w : SignWitness U L) : Boxes.Projective U L ∧ D n U L := by
  have diag := C.tests.diagonal b su w
  exact ⟨Boxes.from_grid C.T C.P diag C.exchange,C.extra diag⟩

theorem CoherentTables.witnesses (h : CoherentTables D) : WitnessTables D := by
  intro X g n _ hx adm need
  obtain ⟨L,t,A,fusion,c⟩ := h X g n hx adm need
  refine ⟨L,t,A,fusion,fun z b => ?_⟩
  obtain ⟨rat,⟨C⟩⟩ := c z b
  exact ⟨rat,C.build b (b.strong rat)⟩

theorem from_coherence {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : CanonicalCovers) (exist : SamplesExist) (tables : CoherentTables D)
    (uniq : OverlapUniqueness (Shared D)) (mirror : Reflection (Report (Shared D)))
    (current : Current (Report (Shared D))) : Goal G :=
  from_witnesses iso prime exist tables.witnesses uniq mirror current

#print axioms Comparisons.build
#print axioms from_coherence
end MonsterRoute.Canonical.Subdivision
