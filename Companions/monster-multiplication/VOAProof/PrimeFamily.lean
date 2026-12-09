import PrimeSeparate
import PrimeRestriction
import PrimePaths
import PrimeSum
import OneTurn

/-! The only extensions required for subdivision are the divisor boxes
and their intersections. We keep the actual inclusions of intersections.
In the split abelian intertwining algebra one may use F=1 and the exchange
factor exp(-2πi i l/n) on ((i,j),(k,l)). This restricts to one on every
box and so gives simultaneous products on precisely these supports. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Prime spectral theorem at a positive fixed algebra. -/
def PrimeTheory : Prop :=
  ∀ (F X : Obj) (p : ℕ), Positive F → Good X → p.Prime →
    ∀ (g : Aut X.V), orderOf g = p → ∀ I : FixedCopy F.V g, Nonempty (PrimeRows F X I p)

variable {n : ℕ} [NeZero n] {U X Y : Obj} {L : Label n → LWModule U.V}
    {S T : AddSubgroup (Label n)}

def Supported (A : Copy U X L S) (T : AddSubgroup (Label n)) (x : X.A) :=
  ∀ i : S, i.val ∉ T → A.gr.p i x = 0

/-- The common conformal extension on the intersection. This is an input
about restrictions of the split extension theorem, with no prime move. -/
structure Common (A : Copy U X L S) (B : Copy U Y L T) where
  F : Obj
  pos : Positive U
  u : Inclusion U.V F.V
  l : Inclusion F.V X.V
  r : Inclusion F.V Y.V
  left : ∀ v, l.f (u.f v) = A.j.f v
  right : ∀ v, r.f (u.f v) = B.j.f v
  lrange : ∀ x, x ∈ LinearMap.range l.f ↔ Supported A T x
  rrange : ∀ y, y ∈ LinearMap.range r.f ↔ Supported B S y

namespace Common
variable {A : Copy U X L S} {B : Copy U Y L T} (C : Common A B)
  {p : ℕ} [NeZero p]

def rev : Common B A :=
  ⟨C.F,C.pos,C.u,C.r,C.l,C.right,C.left,C.rrange,C.lrange⟩

theorem fixed (w : S →+ ZMod p) (ker : ∀ i, w i = 0 ↔ i.val ∈ T) (x) :
    A.gr.turn w x = x ↔ Supported A T x := by
  rw [A.gr.fixed_iff]
  simp only [Supported,ne_eq,ker]

theorem positive {g : Aut X.V} (I : FixedCopy C.F.V g) (per : g^p = 1)
    (hx : Good X) : Positive C.F := by
  let K := T.comap S.subtype
  have base (x) : A.gr.toBlocks.In 0 (C.l.f x) ↔ x ∈ LinearMap.range C.u.f := by
    rw [A.base]
    constructor
    · rintro ⟨v,h⟩
      exact ⟨v,C.l.inj ((C.left v).trans h)⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v,(C.left v).symm⟩
  have nz : U.V.vacuum ≠ 0 := fun h => hx.1 (by rw [← A.j.hom.map_vacuum,h,map_zero])
  have simple := CyclicFinite.simple_copy I hx.2.1.simple (NeZero.pos p) per
  exact positive_extension C.pos nz simple
    (A.gr.restrict K C.l C.u hx.2.1.simple base C.lrange)

include C in
theorem prescribed (pt : PrimeTheory) (dis : Distinct U L) (hp : p.Prime)
    (hx : Good X) (hy : Good Y) (back : Cut T S p)
    (g : Aut X.V) (ord : orderOf g = p) (fx : ∀ x, g x = x ↔ Supported A T x) :
    ∃ Z : Obj, Good Z ∧ point Z = point Y ∧ ∃ e : ExtendsFixed g Z.V, Cyclic p e := by
  obtain ⟨b,s,k⟩ := back
  let I : FixedCopy C.F.V g := ⟨C.l,fun x => (fx x).trans (C.lrange x).symm⟩
  let J : FixedCopy C.F.V (B.gr.turn b) :=
    ⟨C.r,fun x => (fixed (A := B) b k x).trans (C.rrange x).symm⟩
  obtain ⟨R⟩ := pt C.F X p (C.positive I (p := p) (by rw [← ord,pow_orderOf_eq_one]) hx) hx hp g ord I
  exact compare_cut A B dis hp hy b s k I J C.u C.left C.right R

include C in
theorem step (pt : PrimeTheory) (dis : Distinct U L) (hp : p.Prime)
    (hx : Good X) (hy : Good Y) (go : Cut S T p) (back : Cut T S p) :
    Edge (point X) p (point Y) := by
  obtain ⟨a,s,k⟩ := go
  obtain ⟨Z,hz,eq,cy⟩ := C.prescribed pt dis hp hx hy back (A.gr.turn a)
    (A.gr.order a hp.one_lt s) (fixed (A := A) a k)
  exact ⟨X,Z,hx,hz,rfl,eq,_,cy⟩

end Common

/-- A realization at a divisor. -/
structure Stage (U : Obj) (L : Label n → LWModule U.V) (d : ℕ) where
  X : Obj
  good : Good X
  copy : Copy U X L (H n d)

/-- Use a separate copy at the source to keep the given automorphism
on the literal source. The intervening stages may use any carriers. -/
structure Family (X U : Obj) (L : Label n → LWModule U.V) (t : Aut X.V) where
  dis : Distinct U L
  src : Copy U X L (H n n)
  powers : ∀ m : ℕ, ∀ x, (t^m) x = x ↔ ∀ i, (m:ZMod n)*i.val.2 ≠ 0 → src.gr.p i x = 0
  atD : ∀ d, d ∣ n → Stage U L d
  common : ∀ d e p (hd : d ∣ n) (he : e ∣ n), e*p = d → p.Prime →
    Nonempty (Common (atD d hd).copy (atD e he).copy)
  first : ∀ e p (he : e ∣ n), e*p = n → p.Prime → Nonempty (Common src (atD e he).copy)

namespace Family
variable {t : Aut X.V} (D : Family X U L t)

theorem same_index {d e : ℕ} (hd : d ∣ n) (he : e ∣ n) (eq : d = e) :
    point (D.atD d hd).X = point (D.atD e he).X := by subst e; rfl

theorem mirror_points (d : ℕ) (hd : d ∣ n) (hn : 1 < n) (faith : FaithfulSum (H n d))
    (mirror : Mirror U L) :
    point (D.atD d hd).X = point (D.atD (n/d) (Nat.div_dvd_of_dvd hd)).X := by
  let a := D.atD d hd
  let b := D.atD (n/d) (Nat.div_dvd_of_dvd hd)
  exact a.copy.reflected b.copy a.good b.good hn _ faith _ (swapped_sum hd faith).1
    (fun i => ⟨⟨i.val.swap,(swap_mem hd).mpr i.property⟩,rfl,add_comm _ _⟩) mirror

theorem source_point (hx : Good X) (hn : 1 < n) :
    point (D.atD n (dvd_refl n)).X = point X := by
  let j : Inclusion U.V U.V := ⟨LinearMap.id,Function.injective_id,⟨rfl,fun _ _ _ => rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ := (source_sum (n := n)).2 1
  exact (D.atD n _).copy.compare D.src (D.atD n _).good hx hn
    (addBoth _) source_sum.1 (addBoth _) source_sum.1 i i hi hi
    j Function.surjective_id (LinearEquiv.refl _ _) (fun _ _ _ => rfl)

include D in
theorem chain (pt : PrimeTheory) (hx : Good X) (hy : Good Y)
    (target : ∃ j : ExtendsFixed t (D.atD 1 (one_dvd _)).X.V, Cyclic n j)
    {e : ExtendsFixed t Y.V} (cy : Cyclic n e) :
    Chain (point X) n (point Y) := by
  let E := fun d => if hd : d ∣ n then point (D.atD d hd).X else point X
  have one : E 1 = point Y := by
    obtain ⟨f,c⟩ := target
    rw [show E 1 = _ from dite_eq_left (one_dvd n)]
    exact one_turn hx (D.atD 1 _).good hy c cy
  have old : E n = point X := by
    rw [show E n = _ from dite_eq_left (dvd_refl n)]
    exact D.source_point hx cy.1
  rw [← one,← old]
  apply divisors (NeZero.pos n) E (one.symm ▸ (show Member (point Y) from ⟨Y,hy,rfl⟩))
  intro d e p hd eq hp
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : e ∣ n := (show e ∣ d from ⟨p,eq.symm⟩).trans hd
  obtain ⟨C⟩ := D.common d e p hd he eq hp
  obtain ⟨a,b⟩ := cuts hd eq
  rw [show E d = _ from dite_eq_left hd,show E e = _ from dite_eq_left he]
  exact ⟨C.step pt D.dis hp (D.atD d hd).good (D.atD e he).good a b,
    C.rev.step pt D.dis hp (D.atD e he).good (D.atD d hd).good b a⟩

end Family
#print axioms Common.prescribed
#print axioms Common.step
#print axioms Family.mirror_points
#print axioms Family.chain
end MonsterRoute.Canonical.Subdivision
