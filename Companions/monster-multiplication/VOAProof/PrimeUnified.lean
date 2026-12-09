import PrimeType

/-! Detect type zero and prove positivity *before* asking for any
isotropic extensions. Both branches can start with the same pre-type
ordinary calculation, even when the prime and split actions differ. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n t : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

structure BeforeType (I : FixedCopy U.V g) (L : Label n → LWModule U.V) (t : ℕ)
    extends SourceList I L where
  lt : t < n
  residue : TypeResidue (U:=U) L t
  generator : GeneratorSupport U L

/-- Data available before full additive fusion support or extensions. -/
structure BeforeFusion (U : Obj) (L : Label n → LWModule U.V) : Prop where
  ordinary : Ordinary U L
  positive : ∀ x w, (L x).isMod.weight w ≠ ⊥ → w.re ≤ 0 → x = 0 ∧ w = 0
  unit : finrank ℂ ((L 0).isMod.weight 0) = 1
  source : ∃ X : Obj, Good X ∧ Nonempty (Copy U X L (H n n))
  finite : StronglyFinite U.V

structure BeforeExtension (U : Obj) (L : Label n → LWModule U.V) : Prop extends BeforeFusion U L where
  fusion : FusionSupport U L

theorem BeforeFusion.strong (A : BeforeFusion U L) (a : AdmissiblyRational U.V) :
    StronglyRational U.V := ⟨A.finite,a⟩

theorem BeforeExtension.strong (A : BeforeExtension U L) (a : AdmissiblyRational U.V) :
    StronglyRational U.V := A.toBeforeFusion.strong a

theorem BeforeType.positive (A : BeforeType I L t) (hx : Good X)
    (adm : AdmissibleTurn X g n) (samples : HasSamples (X:=X) g n) :
    t = 0 ∧ BeforeFusion U L := by
  have zero := A.toSourceList.toSourceCover.detect hx adm (samples 1 one_pos adm.1) A.generator A.lt A.residue
  subst t
  have res := A.residue.split
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  let B : Listed I L :=
    ⟨A.simple,A.full,A.dis,A.src,A.base,A.phase,fun i pi lt => by
      obtain ⟨s⟩ := samples i pi lt
      exact ⟨s,A.toSourceList.toSourceCover.locate hx per A.generator adm.1 res s⟩⟩
  let R := B.rows hx per
  refine ⟨rfl,R.ordinary adm ?_,R.positive_weight adm,R.src.unit_dimension hx,
    ⟨X,hx,⟨R.src⟩⟩,CyclicFinite.strong_copy I hx.2.1.toStronglyFinite (NeZero.pos n) per⟩
  intro x w m
  obtain ⟨a,ha⟩ := (L x).isLow w m
  obtain ⟨k,hk⟩ := res x
  exact ⟨k+a,by rw [ha,hk];push_cast;ring⟩

def BeforeSplit (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    HasSamples (X:=X) g n ∧
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      Nonempty (BeforeType (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t) ∧
      (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
      (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
        Divisors (pack (fixedTheory g)) L ∧ D n (pack (fixedTheory g)) L)

variable {D : Data}

theorem before_split (b : BeforeSplit D) : SplitOrdinary D := by
  intro X g n _ hx adm
  obtain ⟨live,L,t,⟨A⟩,fusion,extensions⟩ := b X g n hx adm
  obtain ⟨zero,h⟩ := A.positive hx adm live
  have f := fusion zero h
  obtain ⟨boxes,d⟩ := extensions zero ⟨h,f⟩
  subst t
  exact ⟨live,L,⟨A.toSourceList⟩,A.residue.split,boxes,f,d⟩

theorem from_pretype {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeOrdinary) (split : BeforeSplit D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_ordinary iso prime (before_split split) uniq mirror current

#print axioms BeforeType.positive
#print axioms before_split
#print axioms from_pretype
end MonsterRoute.Canonical.Subdivision
