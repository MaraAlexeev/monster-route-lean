import ThinMove
import InvolutionDescent
import InvolutionAscent
import ChargedCopies

/-! Transfer C₂ cofiniteness from the given quiet theory to the mixed
line across their common involution fixed algebra. Only simplicity,
self-duality and one live phase map on the line are needed. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {Y Z : Obj} {g h : Aut leechVOA} {n : ℕ} {z : Aut Z.V} {a : ℂ}
    {e : ExtendsFixed g Y.V}

theorem sparse_cofinite (hy : Good Y) (vac : Z.V.vacuum ≠ 0)
    (simple : Z.V.IsSimple) (sd : Z.V.SelfDual)
    (cy : Cyclic n e) (quiet : Y.quiet)
    (odd : Odd n) (comm : Commute g h) (oh : orderOf h = 2)
    (I : FixedCopy (fixedTheory (g*h)) z) (oz : orderOf z = 2*n)
    (loud : ¬ Z.quiet) (pa : IsPrimitiveRoot a n)
    (s : Sample g n) (p : Z.A →ₗ[ℂ] s.carrier)
    (act : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x,
      p (Z.V.smul (I.j.f u) i x) = s.twist.YM u.val ((n:ℤ)*i) (p x))
    (live : ∃ x ∈ part z a, p x ≠ 0) :
    C2Cofinite Z.V := by
  have pn := lt_trans zero_lt_one cy.1
  have pz : z^(2*n) = 1 := by rw [← oz,pow_orderOf_eq_one]
  obtain ⟨w,ow,⟨A⟩⟩ := source_tower leech_good hy cy comm oh (by decide) odd.coprime_two_right rfl
  obtain ⟨P⟩ := sparse_map leech_good cy I A s p act live
  have c : Cycle z w (2*n) :=
    ⟨by omega,pz,by rw [mul_comm,← ow,pow_orderOf_eq_one],simple,hy.2.1.simple⟩
  obtain ⟨b,S,strip⟩ := P.strip_of_self I A.base vac sd hy.2.1 c (pa.ne_zero pn.ne')
    (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow])
  have u : Anchor z w (I.pairs A.base) :=
    I.graph_pairs A.base pz c.pos ▸ (I.neutral A.base pz c.pos).anchor
  obtain ⟨J,_⟩ := strip.fixed_copy u c pn pa
  have pw : (w^n)^2 = 1 := by rw [← pow_mul,← ow,pow_orderOf_eq_one]
  have pz' : (z^n)^2 = 1 := by rw [← pow_mul,mul_comm,pz]
  have finite := Parity.descend J hy.2.1.simple hy.1 pw hy.2.1.c2Cofinite
  refine (Reflection.original (z^n)).ascend simple pz' (d := 1) ?_ finite
  constructor
  · obtain ⟨x,m,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot loud
    have eq := order_two_negates J.j quiet (by rw [← pow_two,pz']) m
    exact ⟨x,mem.mpr (by rw [neg_one_smul,eq]),m,nx⟩
  intro i hi x hx m
  rcases lt_or_eq_of_le (show i ≤ 0 by omega) with neg|rfl
  · rwa [Z.V.positivity _ neg,Submodule.mem_bot] at m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (Z.V.vacuum_grade.le m)
  have e := mem.mp hx
  rw [map_smul,Aut.map_vacuum,neg_one_smul] at e
  exact neg_fixed_zero _ e.symm

#print axioms sparse_cofinite
end MonsterRoute.Canonical.Quartic
