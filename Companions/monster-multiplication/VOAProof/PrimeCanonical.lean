import PrimeGenerators

/-! It suffices to construct ordinary tables on the canonical fixed
algebras. Transport through an arbitrary fixed copy preserves the
positive condition, the old occurrences and the entire prime test. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U F : Obj} {g : Aut X.V} {p t : ℕ}

theorem fixedIn_bijective (I : FixedCopy U.V g) : Function.Bijective (fixedIn I).f := by
  refine ⟨(fixedIn I).inj,fun x => ?_⟩
  let J := MonsterRoute.Reflection.original g
  obtain ⟨u,h⟩ := (I.range _).mp (J.fx x)
  exact ⟨u,Subtype.ext ((fixedIn_apply I u).trans h)⟩

private def rebase (a : Inclusion U.V F.V) (M : LWModule F.V) : LWModule U.V where
  carrier := M.carrier
  isMod := Products.Clifford.restrict a M.isMod
  h := M.h
  isLow := M.isLow
  realized := M.realized

private theorem rebase_simple (a : Inclusion U.V F.V) (sur : Function.Surjective a.f)
    (M : LWModule F.V) (ir : M.isMod.IsIrreducible) :
    (rebase (U:=U) (F:=F) a M).isMod.IsIrreducible := by
  refine ⟨ir.1,fun S => ir.2 ⟨S.carrier,?_⟩⟩
  intro u k x hx
  obtain ⟨v,rfl⟩ := sur u
  exact S.act_mem v k hx

theorem Positive.transfer (pos : Positive U) (a : Inclusion U.V F.V)
    (bij : Function.Bijective a.f) : Positive F := by
  intro M ir low
  obtain ⟨e,h⟩ := pos (rebase (U:=U) (F:=F) a M)
    (rebase_simple (U:=U) (F:=F) a bij.2 M ir) low
  refine ⟨e.trans (LinearEquiv.ofBijective a.f bij),fun u k v => ?_⟩
  obtain ⟨w,rfl⟩ := bij.2 u
  exact (congrArg a.f (h w k v)).trans (a.hom.map_smul _ _ _)

variable {I : FixedCopy U.V g} {J : FixedCopy F.V g}
    {L : Label p → LWModule F.V}

theorem PrimeCover.transport (R : PrimeCover J L t) (a : Inclusion U.V F.V)
    (bij : Function.Bijective a.f) (comm : ∀ u, J.j.f (a.f u) = I.j.f u) :
    ∃ K : Label p → LWModule U.V, PrimeCover I K t := by
  let b := a.inverse bij
  have inv (u) : b.f (a.f u) = u := (LinearEquiv.ofBijective a.f bij).symm_apply_apply _
  let K := fun x => rebase (U:=U) (F:=F) a (L x)
  refine ⟨K,R.lt,fun x => rebase_simple (U:=U) (F:=F) a bij.2 _ (R.simple x),?_,R.residue,?_⟩
  · intro M ir
    obtain ⟨x,⟨e⟩⟩ := R.full (rebase (U:=F) (F:=U) b M)
      (rebase_simple (U:=F) (F:=U) b (a.inverse_bijective bij).2 M ir)
    refine ⟨x,⟨⟨e.toLinearEquiv,fun u k v => ?_⟩⟩⟩
    have z := e.intertwine_mode (a.f u) k v
    change e.toLinearEquiv (mode (M.isMod.YM (b.f (a.f u))) k v) = _ at z
    rw [inv] at z
    exact z
  intro j
  obtain ⟨f,inj,h⟩ := R.old j
  exact ⟨f,inj,fun u k v => (h (a.f u) k v).trans
    (congrArg (fun y => X.V.smul y k (f v)) (comm u))⟩

def CanonicalCovers : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (p : ℕ) [NeZero p], Good X → p.Prime → orderOf g = p →
    Positive (pack (fixedTheory g)) →
    ∃ (L : Label p → LWModule (fixedTheory g)) (t : ℕ),
      PrimeCover (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t

theorem canonical_covers (h : CanonicalCovers) : PrimeCovers := by
  intro U X p _ pos hx hp g ord I
  have bij := fixedIn_bijective I
  obtain ⟨L,t,R⟩ := h X g p hx hp ord
    (pos.transfer (F:=pack (fixedTheory g)) (fixedIn I) bij)
  obtain ⟨K,c⟩ := R.transport (I:=I) (fixedIn I) bij (fixedIn_apply I)
  exact ⟨K,t,c⟩

/-- Uniform option. One pre-type calculation on the canonical fixed
algebra can feed both branches. Extra data are needed only on an
admissible action, after proving type zero and positivity as indicated. -/
def CanonicalTables (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → 1 < n → orderOf g = n →
    (n.Prime ∧ Positive (pack (fixedTheory g)) ∨ AdmissibleTurn X g n) →
    ∃ (L : Label n → LWModule (fixedTheory g)) (t : ℕ),
      GeneratorTable (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L t ∧
      (AdmissibleTurn X g n → Nonempty (Sample g n) ∧
        (t = 0 → BeforeFusion (pack (fixedTheory g)) L → FusionSupport (pack (fixedTheory g)) L) ∧
        (t = 0 → BeforeExtension (pack (fixedTheory g)) L →
          Divisors (pack (fixedTheory g)) L ∧ D n (pack (fixedTheory g)) L))

variable {D : Data}

/-- Keep the weaker prime hypothesis while also restricting it to
the canonical fixed copy. No shared labels across the two uses. -/
theorem from_fixed {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : CanonicalCovers) (split : GeneratorTables D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_generators iso (canonical_covers prime) split uniq mirror current

theorem from_canonical {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (tables : CanonicalTables D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G := by
  refine from_fixed iso ?_ ?_ uniq mirror current
  · intro X g p _ hx hp ord pos
    obtain ⟨L,t,A,_⟩ := tables X g p hx hp.one_lt ord (Or.inl ⟨hp,pos⟩)
    exact ⟨L,t,A.cover hx hp.one_lt ord⟩
  · intro X g n _ hx adm
    obtain ⟨L,t,A,h⟩ := tables X g n hx adm.1 adm.2.1 (Or.inr adm)
    exact ⟨(h adm).1,L,t,A,(h adm).2⟩

#print axioms PrimeCover.transport
#print axioms canonical_covers
#print axioms from_fixed
#print axioms from_canonical
end MonsterRoute.Canonical.Subdivision
