import HalfColumn
import MixedLevel

/-! Only two forward blocks and one projective column are needed.
The primitive block contributes one current. The block of order n
contributes a nonzero neutral map to the original generator twist.
No hypothesis selects sectors at the other powers of the mixed turn. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Obj} {g h : Aut X.V} {n : ℕ} {z : Aut Z.V} {a : ℂ}
    {e : ExtendsFixed g Y.V} {w : Aut Y.V}

theorem sparse_map (hx : Good X) (cy : Cyclic n e)
    (I : FixedCopy (fixedTheory (g*h)) z) (A : SourceTower e h (g*h) w)
    (s : Sample g n) (p : Z.A →ₗ[ℂ] s.carrier)
    (act : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x,
      p (Z.V.smul (I.j.f u) i x) = s.twist.YM u.val ((n:ℤ)*i) (p x))
    (live : ∃ x ∈ part z a, p x ≠ 0) : Nonempty (I.PartialMap A.base a) := by
  have into (x) : p x ∈ integral s.twist := by
    apply DoubleCover.by_grade Z.V (fun y => p y ∈ integral s.twist) _
      (fun _ _ b c => by rw [map_add]; exact Submodule.add_mem _ b c) x
    intro d y hy
    apply le_iSup (fun i : ℤ => s.twist.weight (i:ℂ)) d
    rw [weight_iff]
    have t := act (fixedTheory (g*h)).conformalVector 1 y
    rw [I.j.conformal,mul_one] at t
    have eq : Z.V.smul Z.V.conformalVector 1 y = (d:ℂ) • y := Z.V.L_zero_grading _ hy
    exact t.symm.trans ((congrArg p eq).trans (map_smul p _ _))
  obtain ⟨q,inj,eq⟩ := insert_sample hx cy s
  obtain ⟨y,hy,ny⟩ := live
  refine ⟨⟨q.comp p,?_,y,hy,fun zero => ny (inj _ (into y) zero)⟩⟩
  intro u i x _
  obtain ⟨v,vu,av⟩ := A.inside u
  change q (p (Z.V.smul (I.j.f u) i x)) = _
  rw [act,vu,eq v _ _ (into x),av]
  rfl

namespace Quartic
variable {g h : Aut leechVOA} {e : ExtendsFixed g Y.V}

theorem sparse_core (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (I : FixedCopy (fixedTheory (g*h)) z) (oz : orderOf z = 2*n)
    (loud : ¬ Z.quiet) (pa : IsPrimitiveRoot a n)
    (s : Sample g n) (p : Z.A →ₗ[ℂ] s.carrier)
    (act : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x,
      p (Z.V.smul (I.j.f u) i x) = s.twist.YM u.val ((n:ℤ)*i) (p x))
    (live : ∃ x ∈ part z a, p x ≠ 0)
    (back : ReverseHalf (X := pack leechVOA) (Z := Z) g h I.j z n) :
    point Y = moonPoint := by
  have pn := lt_trans zero_lt_one cy.1
  have pz : z^(2*n) = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨w,ow,⟨A⟩⟩ := source_tower leech_good hy cy comm oh (by decide) odd.coprime_two_right rfl
  obtain ⟨P⟩ := sparse_map leech_good cy I A s p act live
  have c : Cycle z w (2*n) :=
    ⟨by omega,pz,by rw [mul_comm,← ow,pow_orderOf_eq_one],hz.2.1.simple,hy.2.1.simple⟩
  obtain ⟨b,S,strip⟩ := P.strip I A.base hz.2.1 hy.2.1 c (pa.ne_zero pn.ne')
    (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow])
  have u : Anchor z w (I.pairs A.base) :=
    I.graph_pairs A.base pz c.pos ▸ (I.neutral A.base pz c.pos).anchor
  obtain ⟨J,_⟩ := strip.fixed_copy u c pn pa
  have sq : z^n * z^n = 1 := by rw [← pow_add,← two_mul,pz]
  have charge := (I.j.charge hz.1).trans (((forgetFixed (g*h)).charge leech_good.1).symm.trans leechVOA_centralCharge)
  have iso := leech_of_negation hz charge loud (z^n) (fun _ hx => order_two_negates J.j quiet sq hx)
  obtain ⟨⟨k,ck⟩,_⟩ := transport_inversion iso quiet (half_period (Z := Z) pn oz) J.j
  exact same.mpr (transfer_halves hy hz moon_good cy.1 odd oz ow I A pa P back ck)

theorem sparse_recognizes (hy : Good Y) (hz : Good Z) (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (I : FixedCopy (fixedTheory (g*h)) z) (oz : orderOf z = 2*n)
    (loud : ¬ Z.quiet) (pa : IsPrimitiveRoot a n)
    (s : Sample g n) (p : Z.A →ₗ[ℂ] s.carrier)
    (act : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x,
      p (Z.V.smul (I.j.f u) i x) = s.twist.YM u.val ((n:ℤ)*i) (p x))
    (live : ∃ x ∈ part z a, p x ≠ 0)
    (col : HasColumn (X := pack leechVOA) (Z := Z) I.j (z^n)) :
    point Y = moonPoint := by
  have back := col.extract leech_good.2.1.simple (lt_trans zero_lt_one cy.1) odd comm
    (by rw [← cy.2.1,pow_orderOf_eq_one]) (by rw [← oh,pow_orderOf_eq_one]) oz
  exact sparse_core hy hz cy quiet odd comm oh I oz loud pa s p act live back

#print axioms sparse_core
#print axioms sparse_recognizes
end Quartic
end MonsterRoute.Canonical
