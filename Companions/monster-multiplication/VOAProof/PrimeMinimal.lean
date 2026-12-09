import PrimeUnified
import PrimeNoVacuum

/-! For the prime branch only a covering family of simple classes,
their bottoms and occurrence of row zero in the source are required.
The supplied classes need not be pairwise distinct. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {X U : Obj} {g : Aut X.V} {p t : ℕ} [NeZero p]
    {I : FixedCopy U.V g} {L : Label p → LWModule U.V}

structure PrimeCover (I : FixedCopy U.V g) (L : Label p → LWModule U.V) (t : ℕ) : Prop where
  lt : t < p
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  residue : TypeResidue (U:=U) L t
  old : ∀ j, Appears (F:=U) (Y:=X) I.j (L (0,j))

theorem PrimeCover.ready (A : PrimeCover I L 0)
    (pos : Positive U) (hx : Good X) (hp : p.Prime) (ord : orderOf g = p) :
    AdmissibleTurn X g p := by
  have per : g^p = 1 := by rw [← ord,pow_orderOf_eq_one]
  have high (i) (pi : 0 < i) (lt : i < p) (s : Sample (g^i) p) : 0 < s.w.re := by
    have moving : g^i ≠ 1 := fun e => Nat.not_dvd_of_pos_of_lt pi lt
      (ord ▸ orderOf_dvd_of_pow_eq_one e)
    exact sample_positive I pos hx per moving s
  refine ⟨hp.one_lt,ord,high,?_⟩
  suffices ∀ s : Sample (g^1) p, ∃ k : ℕ, s.w = (k:ℂ)/p by rwa [pow_one] at this
  intro s
  obtain ⟨P⟩ := ground_lift s hx per
  obtain ⟨x,_,e⟩ := P.bottom I per A.full
  obtain ⟨b,h⟩ := A.residue.split x
  rw [← e] at h
  let k : ℤ := (x.1*x.2).val+b*p
  have ne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have eq : (k:ℂ) = (p:ℂ)*s.w := by
    rw [h]
    dsimp [k]
    push_cast
    field_simp
  have posk := congrArg Complex.re eq
  simp at posk
  have pk : 0 < (k:ℝ) := by
    rw [posk]
    exact mul_pos (by exact_mod_cast hp.pos) (high 1 one_pos hp.one_lt s)
  have nk : 0 ≤ k := by exact_mod_cast pk.le
  have c : (k.toNat:ℂ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg nk]
  exact ⟨k.toNat,(eq_div_iff ne).mpr (by rw [c,eq,mul_comm])⟩

def PrimeCovers : Prop :=
  ∀ (U X : Obj) (p : ℕ) [NeZero p], Positive U → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy U.V g,
      ∃ (L : Label p → LWModule U.V) (t : ℕ), PrimeCover I L t

theorem PrimeOrdinary.covers (h : PrimeOrdinary) : PrimeCovers := by
  intro U X p _ pos hx hp g ord I
  obtain ⟨L,⟨A⟩,_,t,lt,res⟩ := h U X p pos hx hp g ord I
  exact ⟨L,t,lt,A.simple,A.full,res,A.toSourceCover.old⟩

variable {D : Data}

theorem prime_of_cover (spec : PrimeCovers) (st : SplitTheory (WithClasses D)) : PrimeTheory := by
  intro F X p pos hx hp g ord I
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,t,R⟩ := spec F X p pos hx hp g ord I
  refine ⟨⟨t,R.lt,fun i j => L (i,j),?_,R.residue,?_,fun zero => ?_⟩⟩
  · intro M ir
    obtain ⟨x,e⟩ := R.full M ir
    exact ⟨x.1.val,x.1.val_lt,x.2.val,x.2.val_lt,by simpa using e⟩
  · intro k _
    rw [Nat.cast_zero]
    exact R.old k
  subst t
  have adm := R.ready pos hx hp ord
  obtain ⟨M,⟨B⟩,_,rows,_,classes⟩ := st X g p hx adm
  obtain ⟨w,K,per,all⟩ := B.exhausts classes I
  let Z := B.atD 1 (one_dvd p)
  refine ⟨Z.X,Z.good,⟨_,axis_cyclic Z.copy adm rows⟩,w,K,per,fun i hi no =>
    all _ (R.simple _) ?_ no⟩
  obtain ⟨b,h⟩ := R.residue.split ((i:ZMod p),(↑(0:ℕ):ZMod p))
  exact ⟨b,by simpa using h.symm⟩

theorem from_covers {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    (prime : PrimeCovers) (split : BeforeSplit D) (uniq : OverlapUniqueness (Shared D))
    (mirror : Reflection (Report (Shared D))) (current : Current (Report (Shared D))) : Goal G := by
  have tables := split_of_simple (split_of_lists (split_ordinary (before_split split)))
  have st := split_of_boxes (boxes_of_tables tables)
    (fun n _ U L r => ⟨r.ordinary,uniq n U L r⟩)
  have pt := prime_of_cover prime st
  exact goal iso (refines pt st)
    (leech_prime pt st (fun n _ U L h d => mirror n U L h d.1))
    (quiet_from_current st mirror current fixed_cofinite)

#print axioms PrimeCover.ready
#print axioms prime_of_cover
#print axioms from_covers
end MonsterRoute.Canonical.Subdivision
