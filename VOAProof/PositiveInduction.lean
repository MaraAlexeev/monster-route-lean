import PositiveRestriction
import PositivePower
import GeneratorTest
import LowCharge

/-! A precise remaining target for induction on positivity. Induction
only visits powers of the original turn. In the smaller-order case
it suffices to embed into an ordinary module, with no simplicity,
weight compatibility, or choice of decomposition upstairs. -/
noncomputable section
namespace MonsterRoute.WeightTransfer
open VOA VOA.Classification.COne Canonical Fractional
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {A B F : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup F] [Module ℂ F] {V : VertexOperatorAlgebra A} {U : VertexOperatorAlgebra B}

theorem nice_source (sr : StronglyRational V) (hol : Holomorphic V) : Nice V := by
  refine ⟨sr,?_⟩
  intro M _ _ T ir no
  let R : IrrModule V := { carrier := M, isMod := T, irreducible := ir }
  have sub : Subsingleton (Φ V) := (Nat.card_eq_one_iff_unique.mp hol.2).1
  have e : Quotient.mk (IrrModule.setoid V) R =
      Quotient.mk (IrrModule.setoid V) (adj V sr) := sub.elim _ _
  have h : Nonempty (ModuleEquiv V T (adjointModule V)) := Quotient.exact e
  exact (no.false h.some).elim

def Inside (T : OrdVModule U F) (V : VertexOperatorAlgebra A) : Prop :=
  ∃ (j : Inclusion U V) (M : Type) (_add : AddCommGroup M) (_modC : Module ℂ M)
    (N : OrdVModule V M) (f : F →ₗ[ℂ] M), Function.Injective f ∧
    ∀ u k y, f (T.toWeakModule.act u k y) = N.toWeakModule.act (j.f u) k (f y)

theorem Inside.identify {T : OrdVModule U F} (h : Inside T V)
    (simple : U.IsSimple) (ir : T.IsIrreducible) (nice : Nice V)
    {a : ℂ} (live : T.weight a ≠ ⊥) (le : a.re ≤ 0) :
    Nonempty (ModuleEquiv U T (adjointModule U)) := by
  obtain ⟨j,M,add,modC,N,f,inj,act⟩ := h
  exact restrict simple j nice N T ir f inj act live le

/-- The actual free action is needed to establish this disjunction.
For the last branch only occurrence of the given weight is used. -/
def Seen (g : Aut V) (n : ℕ) : Prop :=
  ∀ (T : IrrModule (fixedTheory g)) (a : ℂ), T.isMod.weight a ≠ ⊥ →
    Inside T.isMod V ∨
    (∃ i : ℕ, 0 < orderOf (g^i) ∧ orderOf (g^i) < n ∧
      Inside T.isMod (fixedTheory (g^i))) ∨
    ∃ i : ℕ, 0 < i ∧ i < n ∧ ∃ s : Sample (g^i) n, s.twist.weight a ≠ ⊥

theorem nice_fixed (sr : StronglyRational V) (hol : Holomorphic V)
    (g : Aut V) (n : ℕ) (pn : 0 < n) (ord : orderOf g = n)
    (pos : ∀ i : ℕ, 0 < i → i < n → ∀ s : Sample (g^i) n, 0 < s.w.re)
    (cover : ∀ k : ℕ, StronglyRational (fixedTheory (g^k)) ∧ Seen (g^k) (orderOf (g^k))) :
    Nice (fixedTheory g) := by
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    have base := cover 1
    rw [pow_one,ord] at base
    refine ⟨base.1,?_⟩
    intro M _ _ T ir no a live
    by_contra! le
    let P : IrrModule (fixedTheory g) := { carrier := M, isMod := T, irreducible := ir }
    rcases base.2 P a live with up | ⟨i,pm,lt,up⟩ | ⟨i,pi,lt,s,w⟩
    · exact no.false (up.identify base.1.simple ir (nice_source sr hol) live le).some
    · have good := ih _ lt (g^i) pm rfl (positive_power pn ord pos i rfl)
        (fun k => (congrArg (fun t : Aut V => StronglyRational (fixedTheory t) ∧
          Seen t (orderOf t)) (pow_mul g i k)).mp (cover (i*k)))
      exact no.false (up.identify base.1.simple ir good live le).some
    · exact (pos i pi lt s).not_ge ((s.low a w).trans le)

#print axioms nice_source
#print axioms nice_fixed
end MonsterRoute.WeightTransfer
