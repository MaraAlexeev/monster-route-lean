import StaticWindow
import SeedStatic

/-! Choose one target bound from the given quiet successor, before
choosing any mixed rows, pairing or moving operators. The same bound
works for every realization with the indicated placement. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module ModuleVacuum
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem exchange {A F : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup F] [Module ℂ F] {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra F}
    {z : Aut V} {w : Aut W} (J : FixedCopy (fixedTheory z) w) :
    Nonempty (FixedCopy (fixedTheory w) z) := by
  let I := Reflection.original w
  have inside (u) : I.j.f u ∈ LinearMap.range J.j.f := (J.range _).mp (I.fx u)
  let f := J.j.factor I.j inside
  let K := Reflection.original z
  refine ⟨K.j.comp f,fun x => ⟨fun t => ?_,?_⟩⟩
  · obtain ⟨y,rfl⟩ := (K.range x).mp t
    obtain ⟨u,e⟩ := (I.range _).mp (J.fx y)
    exact ⟨u,congrArg K.j.f (J.j.inj ((J.j.factor_apply I.j inside u).trans e))⟩
  · rintro ⟨u,rfl⟩
    exact K.fx (f.f u)

variable {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V} {n : ℕ} [NeZero n]

def Window (g h : Aut leechVOA) (n : ℕ) [NeZero n] (b : ℕ) : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {U : Set (FormalDist (End ℂ A))}
    {C : Seeds.Stress U vac T} {D : Seeds.Rows C (2*n)}
    {E : Seeds.Old C (fixedTheory (g*h))} (B : Reading g h (n := n) D E),
    Nonempty (Seeds.Adjacent D) → (B.data.Test ↔ B.data.Below b)

theorem quiet_window (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    ∃ w : Aut Y.V, orderOf w = n*2 ∧ Nonempty (SourceTower (X := pack leechVOA) (Y := Y) e h (g*h) w) ∧
      ∃ b : ℕ, (∀ d : ℤ, b ≤ d → (fixedTheory (w^n)).grading d ≤ O₂ (fixedTheory (w^n))) ∧
        Window g h n b := by
  obtain ⟨w,ow,⟨S⟩⟩ := source_tower leech_good hy cy comm oh (by decide) odd.coprime_two_right rfl
  have pw : (w^n)^2 = 1 := by rw [← pow_mul,← ow,pow_orderOf_eq_one]
  have fin := Parity.descend (Reflection.original (w^n)) hy.2.1.simple hy.1 pw hy.2.1.c2Cofinite
  obtain ⟨b,cut⟩ := exists_grading_le_O₂ _ fin
  refine ⟨w,ow,⟨S⟩,b,cut,?_⟩
  intro A _ _ T v U C D E B r
  obtain ⟨R⟩ := r
  let P := B.placement R
  let Z := pack R.algebra
  obtain ⟨sf,a,pa,live⟩ := P.prepare hy cy quiet odd comm oh neg
  have pn := lt_trans zero_lt_one cy.1
  have pz := (R.cycle.line R.stress P.stress).period (Placement.root n)
  obtain ⟨M⟩ := sparse_map (Z := Z) leech_good cy P.copy S B.original B.even P.action live
  have c : Products.Cycle P.z w (2*n) :=
    ⟨by omega,pz,by rw [mul_comm,← ow,pow_orderOf_eq_one],sf.simple,hy.2.1.simple⟩
  obtain ⟨_,_,strip⟩ := M.strip_of_self P.copy S.base R.cycle.live sf.selfDual hy.2.1 c
    (pa.ne_zero pn.ne') (by rw [mul_comm 2 n,pow_mul,pa.pow_eq_one,one_pow])
  have u : Anchor P.z w (P.copy.pairs S.base) :=
    P.copy.graph_pairs S.base pz c.pos ▸ (P.copy.neutral S.base pz c.pos).anchor
  obtain ⟨J,_⟩ := strip.fixed_copy u c pn pa
  obtain ⟨I⟩ := exchange J
  obtain ⟨Q,inv,_,unit⟩ := DoubleCover.normalized_of_self R.cycle.live sf.selfDual
  refine (B.realized R).window inv (B.fixed_j R) (R.cycle.line R.stress P.stress) (Placement.root n)
    P.project_grade rfl unit I.j (fun x hx => (I.range x).mp ?_) cut
  simpa using power (fixed.mpr hx) n

#print axioms quiet_window
end MonsterRoute.Canonical.Quartic
