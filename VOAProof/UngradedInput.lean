import OrdinaryAxis
import LeechInput

/-! Uniform comparison in ordinary tensor theory. The extension law
concerns the ungraded product of a given VOA. It has no hypothesis
about eigenspaces or invertibility. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA Products Fractional OppositeTensor
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]

def ExtensionLaw (F : Ordinary.Image W C) : Prop :=
  ∀ (X : Ordinary W) (H : VertexOperatorAlgebra X.V), Good (pack H) →
    ∀ (j : Inclusion W H) (f : Ordinary.Map (Ordinary.vacuum W) X), f.f = j.f →
    (∀ u k x, X.act.act u k x = H.smul (j.f u) k x) →
    ∃ L : ProductObject (F.obj X), L.one = F.unit.hom ≫ F.send f ∧
      (∀ (k : ℤ) x y, F.coefficient L.mul k 0 x y = H.smul x k y) ∧
      ∀ (n : ℂ) l, (∀ k : ℤ, n ≠ k ∨ l ≠ 0) → ∀ x y, F.coefficient L.mul n l x y = 0

def UngradedInput (W : VertexOperatorAlgebra D) : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C)
    (_b : BraidedCategory C) (_e : Balanced C) (_ab : Abelian C)
    (R : Realization W C) (S : SimpleScalars C) (K : OrdinaryComparison R S)
    (s : Scalars R) (F : Ordinary.Image W C),
      s.value=S.value ∧ Consistent K ∧ Nonempty (F.Models K) ∧ ExtensionLaw F

def Occupied (N : ℕ) [NeZero N] : Prop :=
  ∀ (Y : Obj), Good Y → ∀ z : Aut Y.V, orderOf z=N →
    ∀ i : ZMod N, part z (Ordinary.label i) ≠ ⊥

theorem from_ungraded {N : ℕ} [NeZero N] (occ : Occupied N)
    (input : UngradedInput W) : OrdinaryInput W N := by
  obtain ⟨C,cat,mon,braid,bal,ab,R,S,K,s,F,e,c,⟨M⟩,lift⟩ := input
  refine ⟨C,cat,mon,braid,bal,ab,R,S,K,s,e,c,?_⟩
  intro Y hy z o I
  have per : z^N=1 := by rw [← o,pow_orderOf_eq_one]
  obtain ⟨P,b,m,n⟩ := lift (Ordinary.whole I) Y.V hy I.j (Ordinary.inclusion I) rfl
    (fun _ _ _ => rfl)
  let L : Ordinary.Lift F I := ⟨P,b,m,n⟩
  let a := L.onto per K.one hy.2.1.simple (occ Y hy z o)
  exact ⟨_,a,L.axis M per a,L.presents M per a⟩

#print axioms from_ungraded
end MonsterRoute.Canonical.Quartic
