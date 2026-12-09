import PrimeDetect

/-! A prime test on ordinary data alone. The split branch also needs
actual twisted samples, but does not have to describe their contents. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {n : ℕ} [NeZero n]
    {I : FixedCopy U.V g} {L : Label n → LWModule U.V}

def TypeResidue (L : Label n → LWModule U.V) (t : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n → ∃ b : ℤ,
    ((n:ℂ)^2) * ((L (i,j)).h - b) = ((n*i*j+i^2*t:ℕ):ℂ)

theorem TypeResidue.old {t} (R : TypeResidue (U:=U) L t) (x : Label n) (h : x.1 = 0) :
    ∃ k : ℤ, (L x).h = k := by
  obtain ⟨b,hb⟩ := R 0 x.2.val (NeZero.pos n) x.2.val_lt
  have nn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨b,sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 nn))⟩
  simpa [← h] using hb

def PrimeOrdinary : Prop :=
  ∀ (U X : Obj) (p : ℕ) [NeZero p], Positive U → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy U.V g,
      ∃ L : Label p → LWModule U.V, Nonempty (SourceList I L) ∧ SourceClosed U L ∧
        ∃ t < p, TypeResidue (U:=U) L t

theorem prime_ordinary (p : PrimeOrdinary) : PrimeSpectrum := by
  intro U X n pos hx hp g ord I
  let : NeZero n := ⟨hp.ne_zero⟩
  obtain ⟨L,⟨A⟩,closed,t,lt,res⟩ := p U X n pos hx hp g ord I
  have per : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  refine ⟨⟨t,lt,fun i j => L (i,j),fun _ _ _ _ => A.simple _,?_,res,?_,?_⟩⟩
  · intro M ir
    obtain ⟨x,e⟩ := A.full M ir
    exact ⟨x.1.val,x.1.val_lt,x.2.val,x.2.val_lt,by simpa using e⟩
  · intro k _
    rw [Nat.cast_zero]
    exact A.toSourceCover.old k
  · intro i pi hi s
    obtain ⟨x,e,no⟩ := A.nonold hx per closed res.old pi hi s
    exact ⟨x.1.val,x.1.val_lt,x.2.val,x.2.val_lt,by simpa using e,by simpa using no⟩

def HasSamples {X : Obj} (g : Aut X.V) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → Nonempty (Sample (g^i) n)

def SplitOrdinary (D : Data) : Prop :=
  ∀ (X : Obj) (g : Aut X.V) (n : ℕ) [NeZero n], Good X → AdmissibleTurn X g n →
    HasSamples (X:=X) g n ∧
    ∃ L : Label n → LWModule (fixedTheory g),
      Nonempty (SourceList (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L) ∧
      (∀ x, ∃ k : ℤ, (L x).h = ((x.1*x.2).val:ℂ)/n + k) ∧
      Divisors (pack (fixedTheory g)) L ∧ Shared D n (pack (fixedTheory g)) L

variable {D : Data}

theorem split_ordinary (p : SplitOrdinary D) : SplitLists D := by
  intro X g n _ hx adm
  obtain ⟨samples,L,⟨A⟩,res,boxes,d⟩ := p X g n hx adm
  have per : g^n = 1 := by rw [← adm.2.1,pow_orderOf_eq_one]
  refine ⟨L,⟨⟨A.simple,A.full,A.dis,A.src,A.base,A.phase,?_⟩⟩,?_,boxes,d⟩
  · intro i pi lt
    obtain ⟨s⟩ := samples i pi lt
    exact ⟨s,A.toSourceCover.locate hx per d.fusion.generator adm.1 res s⟩
  · intro x w m
    obtain ⟨a,ha⟩ := (L x).isLow w m
    obtain ⟨k,hk⟩ := res x
    exact ⟨k+a,by rw [ha,hk];push_cast;ring⟩

theorem from_ordinary {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeOrdinary) (split : SplitOrdinary D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G :=
  from_boxes iso (prime_ordinary prime)
    (boxes_of_tables (split_of_simple (split_of_lists (split_ordinary split))))
    (fun n _ U L r => ⟨r.ordinary,uniq n U L r⟩) mirror current

#print axioms prime_ordinary
#print axioms split_ordinary
#print axioms from_ordinary
end MonsterRoute.Canonical.Subdivision
