import PrimeNeededRoute
import PrimeBoxDivisors

/-! Assemble only the divisor tables that are used. Samples on powers
still come from universal generator existence. The ordinary comparison
now receives a prior diagonal sign witness before any box is built. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

/-- One sample on every admissible generator. -/
def SamplesExist : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    Nonempty (Sample g n)

/-- The remaining ordinary inputs, staged in the order of their use. -/
def WitnessTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n → Needed X g n →
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      GeneratorTable (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
      (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
      (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
        AdmissiblyRational (fixedTheory g) ∧
        (SignWitness (pack (fixedTheory g)) L →
          Boxes.Projective (pack (fixedTheory g)) L ∧ D n (pack (fixedTheory g)) L))

variable {D : Data}

theorem witness_tables (exist : SamplesExist) (tables : WitnessTables D)
    (uniq : OverlapUniqueness (Shared D)) : NeededSplit (WithClasses (Report (Shared D))) := by
  intro X g n _ hx adm need
  obtain ⟨L,t,A,support,boxes⟩ := tables X g n hx adm need
  obtain ⟨B⟩ := A.source hx adm.1 adm.2.1
  have zero := B.detect hx adm (by rw [pow_one];exact exist X g n hx adm) A.support A.lt A.residue
  subst t
  have samples : HasSamples (X:=X) g n := by
    intro i pi lt
    have moving : g^i ≠ 1 := pow_ne_one_of_lt_orderOf pi.ne' (adm.2.1.symm ▸ lt)
    have ready := B.admissible_power hx adm A.support A.residue.split moving
    let _ : NeZero (orderOf (g^i)) := ⟨(lt_trans zero_lt_one ready.1).ne'⟩
    obtain ⟨s⟩ := exist X (g^i) _ hx ready
    obtain ⟨a,_⟩ := pad_sample (NeZero.pos n)
      (show orderOf (g^i) ∣ n by rw [← adm.2.1];exact orderOf_pow_dvd _)
      (pow_orderOf_eq_one _) s
    exact ⟨a⟩
  let T : BeforeType (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L 0 :=
    ⟨⟨B,A.distinct hx adm samples⟩,A.lt,A.residue,A.support⟩
  obtain ⟨_,b⟩ := T.positive hx adm samples
  have fusion := support rfl b
  let E : BeforeExtension (pack (fixedTheory g)) L := ⟨b,fusion⟩
  obtain ⟨rat,after⟩ := boxes rfl E
  obtain ⟨pr,d⟩ := after (B.witness hx adm.2.1 adm.1 E (E.strong rat) need)
  have ext := Boxes.divisors b pr
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  let listed : Listed (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L :=
    ⟨B.simple,B.full,b.ordinary.dis,B.src,B.base,B.phase,fun i pi lt => by
      obtain ⟨s⟩ := samples i pi lt
      exact ⟨s,B.locate hx per A.support adm.1 A.residue.split s⟩⟩
  let R := listed.rows hx per
  have st (k) (hk : k ∣ n) : Nonempty (Stage (pack (fixedTheory g)) L k) := by
    by_cases e : k = n
    · subst k
      exact ⟨⟨X,hx,R.src⟩⟩
    obtain ⟨Y,sy,⟨P⟩⟩ := ext.box k hk e
    let C := P.box R.src b.finite.vacuum_ne_zero R.simple R.dis fusion
    exact ⟨⟨Y,good_box hk b.finite b.ordinary fusion C sy,C⟩⟩
  let report : Report (Shared D) n (pack (fixedTheory g)) L :=
    ⟨⟨fusion,d⟩,b.ordinary,b.positive,b.unit,b.source,st,b.finite⟩
  refine ⟨L,independent hx (b.ordinary.base_positive R.src) b.ordinary.dis R.src R.kernel st
    (uniq n _ _ report),R.read_first hx adm.1 per,?_,report,b.ordinary.complete⟩
  intro i pi lt
  obtain ⟨s,c⟩ := R.rows i pi lt
  exact lift_of_occurrence hx (NeZero.pos n) per s _ (R.simple _) (c.live 0)

theorem from_witnesses {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : CanonicalCovers) (exist : SamplesExist) (tables : WitnessTables D)
    (uniq : OverlapUniqueness (Shared D)) (mirror : Reflection (Report (Shared D)))
    (current : Current (Report (Shared D))) : Goal G :=
  needed_goal iso prime (witness_tables exist tables uniq) mirror current

#print axioms from_witnesses
end MonsterRoute.Canonical.Subdivision
