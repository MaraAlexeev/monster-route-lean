import MixedSelf
import PartialExtension
import MixedCurrents

/-! A good successor of the product turn alone forces an actual
half-period fixed algebra in the original quiet successor. The product
successor is Leech and the common algebra is a copy of Leech plus.
This part needs no reverse move and no auxiliary algebra. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Obj} {g h : Aut X.V} {n : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}
  {z : Aut Z.V} {w : Aut Y.V} {a : ℂ}

structure Labelled {t : Aut X.V} (j : ExtendsFixed t Z.V) (N : ℕ)
    (z : Aut Z.V) (a : ℂ) : Prop where
  cy : Cyclic N j
  pr : IsPrimitiveRoot a N
  ord : orderOf z = N
  fix : ∀ x, z x = x ↔ x ∈ LinearMap.range j.f
  sec : ∀ i : ℕ, 0 < i → i < N → Sector N i j z (a^i)

theorem label_edge {t : Aut X.V} {j : ExtendsFixed t Z.V} (cj : Cyclic n j) :
    ∃ z a, Labelled (X := X) (Z := Z) j n z a := by
  obtain ⟨z,a,pr,ord,fix,sec⟩ := cj.2.2
  exact ⟨z,a,cj,pr,ord,fix,sec⟩

def Labelled.base {t : Aut X.V} {j : ExtendsFixed t Z.V}
    (L : Labelled (X := X) (Z := Z) j n z a) : FixedCopy (fixedTheory t) z :=
  ⟨j,L.fix⟩

theorem even_map (hx : Good X) (cy : Cyclic n e) (odd : Odd n) (comm : Commute g h)
    (oh : orderOf h = 2) (L : Labelled (X := X) (Z := Z) j (2*n) z a)
    (A : SourceTower e h (g*h) w) :
    IsPrimitiveRoot (a^(n+1)) n ∧ Nonempty (L.base.PartialMap A.base (a^(n+1))) := by
  have hn := cy.1
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hodd : h^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hh : (g*h)^n = h := by rw [comm.mul_pow,pg,hodd,one_mul]
  have hg : (g*h)^(n+1) = g := by rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  obtain ⟨s,p,into,act,y,hy,ny⟩ := power_sector (X := X) (Y := Z) (by omega : 0 < n)
    (by decide : 0 < 2) rfl pg hg (L.sec (n+1) (by omega) (by omega))
  obtain ⟨q,inj,eq⟩ := insert_sample hx cy s
  refine ⟨(odd_labels hn odd hg hh _ L.pr).2.1,⟨⟨q.comp p,?_,y,hy,fun zero => ny (inj _ (into y) zero)⟩⟩⟩
  intro u i x _
  obtain ⟨v,vu,av⟩ := A.inside u
  change q (p (Z.V.smul (j.f u) i x)) = _
  rw [act,vu,eq v _ _ (into x),av]
  rfl

theorem half_copy (hx : Good X) (hy : Good Y) (hz : Good Z)
    (cy : Cyclic n e) (odd : Odd n) (comm : Commute g h)
    (oh : orderOf h = 2) (L : Labelled (X := X) (Z := Z) j (2*n) z a)
    (A : SourceTower e h (g*h) w) (ow : orderOf w = n*2) :
    Nonempty (FixedCopy (fixedTheory (z^n)) (w^n)) := by
  have pn := lt_trans zero_lt_one cy.1
  have pz : z^(2*n) = 1 := by rw [← L.ord,pow_orderOf_eq_one]
  have c : Cycle z w (2*n) :=
    ⟨by omega,pz,by rw [mul_comm,← ow,pow_orderOf_eq_one],hz.2.1.simple,hy.2.1.simple⟩
  obtain ⟨pa,⟨P⟩⟩ := even_map hx cy odd comm oh L A
  obtain ⟨b,S,s⟩ := P.strip L.base A.base hz.2.1 hy.2.1 c (pa.ne_zero pn.ne')
    (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow])
  have u : Anchor z w (L.base.pairs A.base) :=
    L.base.graph_pairs A.base pz c.pos ▸ (L.base.neutral A.base pz c.pos).anchor
  obtain ⟨I,_⟩ := s.fixed_copy u c pn pa
  exact ⟨I⟩

namespace Quartic
variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V} {j : ExtendsFixed (g*h) Z.V}

theorem mixed_half (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (neg : ∀ x ∈ leechVOA.grading 1, h x = -x)
    (L : Labelled (X := pack leechVOA) (Z := Z) j (2*n) z a) :
    Iso Z (pack leechVOA) ∧ (∀ x ∈ Z.V.grading 1, (z^n) x = -x) ∧
      ∃ w : Aut Y.V, orderOf w = n*2 ∧ Nonempty (FixedCopy (fixedTheory (z^n)) (w^n)) := by
  obtain ⟨w,ow,⟨A⟩⟩ := source_tower leech_good hy cy comm oh (by decide) odd.coprime_two_right rfl
  obtain ⟨I⟩ := half_copy leech_good hy hz cy odd comm oh L A ow
  have sq : z^n * z^n = 1 := by rw [← pow_add,← two_mul,← L.ord,pow_orderOf_eq_one]
  obtain ⟨iso,inv⟩ := mixed_is_leech hz cy quiet odd neg L.cy sq I.j
  exact ⟨iso,inv,w,ow,⟨I⟩⟩
end Quartic
#print axioms half_copy
#print axioms Quartic.mixed_half
end MonsterRoute.Canonical
