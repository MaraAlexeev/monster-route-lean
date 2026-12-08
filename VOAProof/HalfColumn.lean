import HalfSeed
import HalfGrading
import OddOrbifold

/-! A projective half-column replaces the reverse move altogether.
No twisted module for the mixed successor, no inverse embedding, and
no simplicity or generation of the column are part of the input. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Z Y : Obj} {t g h : Aut X.V} {n : ℕ} {z : Aut Z.V}

/-- Raw fields on the half-column, including the common neutral action
on one old phase. The grading indexing the fields can be any finite
abelian group acting by translations on the column labels. -/
def HasColumn (j : ExtendsFixed t Z.V) (v : Aut Z.V) : Prop :=
  ∃ (G : Type) (_group : AddCommGroup G) (_fin : Fintype G)
    (M : Type) (_add : AddCommGroup M) (_mod : @Module ℂ M _ _add.toAddCommMonoid)
    (D : Fields G v M) (_R : Grading D) (p : X.A →ₗ[ℂ] M),
    (∀ u, D.P.In 0 (j.f u)) ∧
    (∀ (u : (orbifold (Subgroup.zpowers t)).carrier) i x,
      p (X.V.smul u.val i x) = D.Y (j.f u) (2*i) (p x)) ∧
    ∃ x ∈ part t (-1), p x ≠ 0

theorem HasColumn.extract {j : ExtendsFixed (g*h) Z.V}
    (col : HasColumn (X := X) (Z := Z) j (z^n))
    (simple : X.V.IsSimple) (pn : 0 < n) (odd : Odd n)
    (comm : Commute g h) (pg : g^n = 1) (ph : h^2 = 1) (oz : orderOf z = 2*n) :
    ReverseHalf (X := X) (Z := Z) g h j z n := by
  obtain ⟨G,grp,fin,M,ad,mo,D,R,p,zero,act,live⟩ := col
  have inter : HalfSeed.Acts (X := X) (Z := Z) j R.twist p := fun u i x => by
    rw [act,R.unchanged (zero u)]
  have pv : (z^n)^2 = 1 := by rw [← pow_mul,mul_comm,← oz,pow_orderOf_eq_one]
  have pt : (g*h)^(2*n) = 1 := by
    rw [comm.mul_pow,mul_comm 2 n,pow_mul,pg,one_pow,one_mul,mul_comm n 2,pow_mul,ph,one_pow]
  obtain ⟨s,q,eq,x,m,nx⟩ := HalfSeed.extract (T := R.twist) simple (by omega : 0 < 2*n) pt
    (by rw [pow_mul,neg_one_sq,one_pow]) pv R.grid inter live
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hg : (g*h)^(n+1) = g := by
    rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  have hx := power m n
  have gx := power m (n+1)
  obtain ⟨k,hk⟩ := odd
  rw [hh,hk,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul] at hx
  rw [hg,pow_succ,hk,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,← pow_two,neg_one_sq,one_smul] at gx
  exact ⟨s,q,HalfSeed.into eq,eq,-1,IsPrimitiveRoot.neg_one 0 (by decide),x,gx,hx,nx⟩

namespace Quartic
open Lifts
variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V} {a : ℂ}

theorem column_recognizes (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (L : Labelled (X := pack leechVOA) (Z := Z) j (2*n) z a)
    (col : HasColumn (X := pack leechVOA) (Z := Z) j (z^n)) :
    point Y = moonPoint := by
  obtain ⟨⟨k,ck⟩,_⟩ := plus_of_mixed hy hz cy quiet odd comm oh neg L
  have back := col.extract leech_good.2.1.simple (lt_trans zero_lt_one cy.1) odd comm
    (by rw [← cy.2.1,pow_orderOf_eq_one]) (by rw [← oh,pow_orderOf_eq_one]) L.ord
  exact same.mpr (reverse_identifies leech_good hy hz moon_good cy odd comm oh L back ck)

#print axioms column_recognizes
end Quartic
#print axioms HasColumn.extract
end MonsterRoute.Canonical
