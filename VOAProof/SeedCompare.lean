import SeedBridge
import SeedOperator

/-! From the adjacent operator to the odd comparison, including
the scalar alternative for the reverse passage. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {t : FormalDist (End ℂ A)}
    {D : Seeds.Cycle U t vac T (2*n)} {C : Seeds.Stress (insert t U) vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}

namespace Placement
variable (B : Placement g h D C)

theorem prepare (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    StronglyFinite (D.algebra C) ∧ ∃ a : ℂ, IsPrimitiveRoot a n ∧ ∃ x ∈ part B.z a, B.even x ≠ 0 := by
  have hn := cy.1
  have pg : g^n = 1 := by rw [← cy.2.1,pow_orderOf_eq_one]
  have ph : h^2 = 1 := by rw [← oh,pow_orderOf_eq_one]
  have hh : (g*h)^n = h := by
    obtain ⟨k,hk⟩ := odd
    rw [comm.mul_pow,pg,one_mul,hk,pow_succ,pow_mul,ph,one_pow,one_mul]
  have hg : (g*h)^(n+1) = g := by
    rw [pow_succ,hh,← mul_assoc,← comm.eq,mul_assoc,← pow_two,ph,mul_one]
  have pa := (odd_labels (X := pack leechVOA) hn odd hg hh _ (root n)).2.1
  obtain ⟨x,m,l⟩ := B.live
  have t := (D.line C B.stress).eigen (root n)
    (show D.toBlocks.In ((n+1:ℕ) : ZMod (2*n)) x from m)
  rw [ZMod.val_natCast_of_lt (by omega : n+1 < 2*n)] at t
  have sd := B.self hh neg
  have si := D.isSimple C B.stress
  have f := sparse_cofinite (Z := pack (D.algebra C)) hy D.live si sd cy quiet odd comm oh
    B.copy B.exact_order B.loud pa B.original B.even B.action ⟨x,t,l⟩
  exact ⟨⟨si,sd,f⟩,_,pa,x,t,l⟩

def Back : Prop :=
  ReverseHalf (X := pack leechVOA) (Z := pack (D.algebra C)) g h B.j B.z n

theorem compare (test : B.Test) (back : B.Back)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint := by
  obtain ⟨sf,a,pa,l⟩ := B.prepare hy cy quiet odd comm oh neg
  have good : Good (pack (D.algebra C)) := ⟨D.live,(B.neutral_test test).regular sf⟩
  exact sparse_core hy good cy quiet odd comm oh B.copy B.exact_order B.loud pa
    B.original B.even B.action l back

/-- Old output should be the old negative phase, or its ambient ordinary space.
The constructor uses only the scalar test and the neutral restriction. -/
structure Passage (M E : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E] where
  data : OldReturns (B.z^n) M E
  responses : Responses data.probes A
  evaluated : data.table.Evaluated responses
  test : Fractional.Column.Test (B.z^n) responses
  old : (pack leechVOA).A →ₗ[ℂ] M
  live : ∃ x ∈ part (g*h) (-1), old x ≠ 0
  neutral : ∀ (u : (orbifold (Subgroup.zpowers (g*h))).carrier) i x t,
    data.probes.p t (old (leechVOA.smul u.val i x)) =
      responses.value (B.j.f u) (2*i) (old x) t

theorem back_of_passage {M E : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]
    (P : B.Passage M E) (pn : 0 < n) (odd : Odd n) (comm : Commute g h)
    (pg : g^n = 1) (ph : h^2 = 1) : B.Back := by
  have per : (B.z^n)^2 = 1 := by
    rw [← pow_mul]
    exact (congrArg (fun m : ℕ => B.z^m) (mul_comm n 2)).trans ((D.line C B.stress).period (root n))
  let Q : ReturnTests (X := pack leechVOA) (Z := pack (D.algebra C)) (g := g) (h := h)
      B.j (B.z^n) (Mark (B.z^n) E) M :=
    ⟨P.data.probes,P.data.table,P.responses,P.evaluated,P.test.laws per,P.old,P.live,P.neutral⟩
  exact Q.extract leech_good.2.1.simple pn odd comm pg ph B.exact_order

#print axioms prepare
#print axioms compare
#print axioms back_of_passage
end Placement

/-- Old neutral placement for the one-operator construction. The
first current and the exact order are automatic. -/
def place {C : Seeds.Stress U vac T} {D : Seeds.Rows C (2*n)} (R : Seeds.Adjacent D)
    (j : ExtendsFixed (g*h) R.algebra)
    (neutral : ∀ x, D.p 0 x = x ↔ x ∈ LinearMap.range j.f)
    (s : Sample g n) (p : A →ₗ[ℂ] s.carrier)
    (act : ∀ u i x, p (R.algebra.smul (j.f u) i x) = s.twist.YM u.val ((n:ℤ)*i) (p x))
    (live : ∃ x, D.p ((n+1:ℕ) : ZMod (2*n)) x = x ∧ p x ≠ 0) :
    Placement g h R.cycle R.stress :=
  ⟨C.supplied,j,neutral,R.first.2,s,p,act,live⟩

#print axioms place
end MonsterRoute.Canonical.Quartic
