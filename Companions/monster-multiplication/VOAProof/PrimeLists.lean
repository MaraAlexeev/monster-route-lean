import PrimeRowPhases

/-! Input by ordinary lists. A single map per twisted label suffices.
Source and divisor algebras require just their ordinary summands. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {X U : Obj} {L : Label n → LWModule U.V}
    {g : Aut X.V} {I : FixedCopy U.V g}

structure Listed (I : FixedCopy U.V g) (L : Label n → LWModule U.V) where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  dis : Distinct U L
  src : Presentation U X L (H n n)
  base : ∀ u, src.j.f u = I.j.f u
  phase : ∀ j x, g (src.put j x) = Fractional.root n ^ j.val.2.val • src.put j x
  live : ∀ i : ℕ, 0 < i → i < n → ∃ s : Sample (g^i) n,
    ∀ j, ∃ f : intoTwist I s (L (i,j)), f ≠ 0

def Listed.rows (A : Listed I L) (hx : Good X) (per : g^n = 1) : RowList I L :=
  { simple := A.simple
    full := A.full
    dis := A.dis
    src := A.src.old A.phase I A.base A.simple A.dis
    base := A.base
    phase := A.phase
    rows := fun i pi lt => by
      obtain ⟨s,h⟩ := A.live i pi lt
      exact ⟨s,constituents_of_live hx per A.simple A.dis A.src A.phase h⟩ }

def PrimeLists : Prop :=
  ∀ (U X : Obj) (p : ℕ) [NeZero p], Positive U → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy U.V g,
      ∃ L : Label p → LWModule U.V, Nonempty (Listed I L) ∧
        ∃ t < p, ∀ i j : ℕ, i < p → j < p → ∃ b : ℤ,
          ((p:ℂ)^2) * ((L (i,j)).h - b) = ((p*i*j+i^2*t:ℕ):ℂ)

theorem prime_of_lists (p : PrimeLists) : PrimeTables := by
  intro U X n _ pos hx hp g ord I
  obtain ⟨L,⟨A⟩,t⟩ := p U X n pos hx hp g ord I
  exact ⟨L,⟨A.rows hx (by rw [← ord,pow_orderOf_eq_one])⟩,t⟩

/-- The extra ordinary data are shared by all applications on this
table. For example D can include admissible rationality, giving strong
rationality by Report.strong. -/
structure Shared (D : Data) (n : ℕ) [NeZero n] (U : Obj) (L : Label n → LWModule U.V) : Prop where
  fusion : FusionSupport U L
  extra : D n U L

structure Divisors (U : Obj) (L : Label n → LWModule U.V) : Prop where
  box : ∀ d, d ∣ n → d ≠ n → ∃ Y : Obj, Y.V.IsSimple ∧ Nonempty (Presentation U Y L (H n d))

def SplitLists (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    ∃ L : Label n → LWModule (fixedTheory g),
      Nonempty (Listed (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L) ∧
      (∀ x w, (L x).isMod.weight w ≠ ⊥ → ∃ k : ℤ, w = ((x.1*x.2).val:ℂ)/n + k) ∧
      Divisors (pack (fixedTheory g)) L ∧ Shared D n (pack (fixedTheory g)) L

variable {D : Data}

theorem split_of_lists (s : SplitLists D) : SimpleTables (Shared D) := by
  intro X g n _ hx adm
  obtain ⟨L,⟨A⟩,res,boxes,d⟩ := s X g n hx adm
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  let R := A.rows hx per
  refine ⟨L,⟨R⟩,res,d.fusion,fun k hk => ?_,d⟩
  by_cases e : k = n
  · subst k
    exact ⟨X,hx.2.1.simple,⟨R.src⟩⟩
  obtain ⟨Y,sy,⟨B⟩⟩ := boxes.box k hk e
  have nz : (pack (fixedTheory g)).V.vacuum ≠ 0 := fun h => hx.1
    (by rw [← R.src.j.hom.map_vacuum,h,map_zero])
  exact ⟨Y,sy,⟨B.box R.src nz R.simple R.dis d.fusion⟩⟩

theorem from_lists {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeLists) (split : SplitLists D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_simple_tables iso (prime_of_lists prime) (split_of_lists split) uniq mirror current

#print axioms Listed.rows
#print axioms split_of_lists
#print axioms from_lists
end MonsterRoute.Canonical.Subdivision
