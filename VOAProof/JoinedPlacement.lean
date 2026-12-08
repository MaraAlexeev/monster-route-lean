import JoinReads
import GroundFromUnit
import OrdinaryReading

/-! Place the joined ordinary models and read the even summand.
Both the current and the old sample map follow from induction. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor OppositeTensor.Phases
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n : ℕ} [NeZero n] {g h : Aut leechVOA}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {R : Realization (fixedTheory (g*h)) C} {S : SimpleScalars C} (K : OrdinaryComparison R S)
    (s : Scalars R) (same : s.value=S.value)
    {A : Phases C (ZMod (2*n))} {a : A.Onto} (B : Phases.Axis A a R leechVOA)
    (base : ∀ u, B.split.put 0 (B.base u) = u.val) (mark : B.Marked (g*h))
    (c : C2Cofinite (fixedTheory (g*h)))

include base in
omit [Abelian C] in
private theorem shrink_read {P : LWModule (fixedTheory (g*h))} {t : Aut leechVOA} {k : ℕ}
    (eq : (g*h)^k=t) (per : t^n=1)
    (u : Sample ((g*h)^k) (2*n)) (q : B.Read P u) :
    ∃ v : Sample t n, ∃ f : P.carrier →ₗ[ℂ] v.carrier, (∃ x, f x ≠ 0) ∧
      ∀ w i x, f (P.isMod.act w i x) = v.twist.YM w.val ((n:ℤ)*i) (f x) := by
  subst t
  let v : Sample ((g*h)^k) n := {
    carrier := u.carrier
    twist := shrink u.twist (NeZero.pos n) (by decide : 0 < 2) rfl
    simple := shrink_simple u.twist (NeZero.pos n) (by decide : 0 < 2) rfl per u.simple
    w := u.w, low := u.low, x := u.x, mem := u.mem, ne := u.ne }
  obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.realized
  refine ⟨v,q.put,⟨x,fun z => nx (q.inj (z.trans (map_zero _).symm))⟩,?_⟩
  intro w i y
  rw [q.act,base]
  change u.twist.YM w.val (i*(2*n:ℕ)) _ = u.twist.YM w.val ((2:ℕ)*(n*i)) _
  push_cast
  ring_nf
  rfl

include same base mark c in
private theorem even_read {P : Phases C (ZMod (2*n))} (p : P.Onto)
    (eq : (g*h)^(n+1)=g) (per : g^n=1)
    (t : S.Pair (A.obj 1) (P.obj 1) ((Fractional.root (2*n))⁻¹)) :
    Nonempty (EvenRead g h (P.row p R ((n+1:ℕ) : ZMod (2*n))) n) := by
  have z := (t.symm.pow p (n+1)).symm
  rw [inv_pow] at z
  obtain ⟨u,⟨q⟩⟩ := Axis.read_at mark s same c (P.invertible p _) z
  obtain ⟨v,f,l,m⟩ := shrink_read B base eq per u q
  exact ⟨⟨v,f,l,m⟩⟩

include same base mark in
theorem place_join (consistent : Consistent K) (left : K.UnitLaw B)
    (odd : Odd n) (eq : (g*h)^(n+1)=g) (per : g^n=1)
    (adm : AdmissibleTurn (pack leechVOA) (g*h) (2*n))
    (live : ∀ u : Sample (g*h) (2*n), u.twist.weight 1 ≠ ⊥)
    (F : Phases C (ZMod n)) (H : Phases C (ZMod 2)) (u : F.Onto) (v : H.Onto)
    (pair : S.Pair (A.obj 1) (((axes odd F H u v).pull (indices n)).obj 1)
      ((Fractional.root (2*n))⁻¹))
    (int : ∀ i, ∃ d : ℤ, ((axes odd F H u v).row (onto_axes odd F H u v) R (labels n i)).h=d) :
    TransverseModels g h odd := by
  let P := (axes odd F H u v).pull (indices n)
  let p := (axes odd F H u v).pull_onto (indices n) (onto_axes odd F H u v)
  have sf := old_strong mark.1
  have ir (i) : (P.row p R i).IsIrreducibleLW := R.simple _ _
  have z := (K.vacuum (consistent _ (P.invertible p 0))).mpr ⟨P.one.symm⟩
  have pos := Axis.positive_of_pair p s same mark sf.c2Cofinite pair adm.2.2.1
  obtain ⟨D⟩ := RowSum.ground_of_unit sf.simple (ir 0) z int pos
  obtain ⟨E⟩ := even_read s same B base mark sf.c2Cofinite p eq per pair
  obtain ⟨T⟩ := reading D adm.1 ir E
  have one := Axis.first_of_pair p s same mark sf.c2Cofinite pair (int 1) live
  have tr := transverse_of_pair a p K.one (Fractional.primitive (NeZero.pos _)).inv pair
  exact ⟨C,_,_,_,_,_,R,S,K,A,a,B,F,H,u,v,_,_,_,_,_,_,_,_,_,T,⟨D.embeddings adm.1 ir⟩,one,left,tr⟩

#print axioms place_join
end MonsterRoute.Canonical.Quartic
