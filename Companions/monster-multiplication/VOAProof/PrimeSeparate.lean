import PrimeCopies
import PrimeRows

/-! Restriction to the original split base separates a moving phase
from the opposite extension. Only the kernel and the original simple
classes matter. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n p : ℕ} [NeZero n] [NeZero p] {U F X Y : Obj}
    {S T : AddSubgroup (Label n)} {L : Label n → LWModule U.V}
    (A : Copy U X L S) (B : Copy U Y L T)

def Distinct (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∀ i j (f : (L i).carrier →ₗ[ℂ] (L j).carrier),
    (∀ u k x, f (mode ((L i).isMod.YM u) k x) = mode ((L j).isMod.YM u) k (f x)) →
      (∃ x, f x ≠ 0) → i = j

private theorem first {G : Type} [AddCommGroup G] [Fintype G] (D : Grading Y.V G)
    (b : G →+ ZMod p) (hp : 1 < p) (sur : Function.Surjective b) :
    part (D.turn b) (Fractional.root p) ≠ ⊥ ∧
    ∀ x, (x ∈ part (D.turn b) (Fractional.root p) ↔ ∀ i, b i ≠ 1 → D.p i x = 0) := by
  have one : (1 : ZMod p).val = 1 := by simpa using ZMod.val_natCast_of_lt hp
  have h := D.eigen_iff b 1
  rw [one,pow_one] at h
  obtain ⟨i,hi⟩ := sur 1
  obtain ⟨x,hx,nx⟩ := D.live i
  have t : x ∈ part (D.turn b) (Fractional.root p) := (h x).mpr
    ((D.iff_inside b).mp (hi ▸ D.inside b hx))
  exact ⟨fun eq => nx (eq.le t),h⟩

include A B in
theorem apart (dis : Distinct U L) (hp : 1 < p)
    (b : T →+ ZMod p) (sur : Function.Surjective b) (ker : ∀ i, b i = 0 ↔ i.val ∈ S)
    {g : Aut X.V} (I : FixedCopy F.V g) (J : FixedCopy F.V (B.gr.turn b))
    (u : Inclusion U.V F.V) (l : ∀ v, I.j.f (u.f v) = A.j.f v)
    (r : ∀ v, J.j.f (u.f v) = B.j.f v) :
    ¬ Nonempty (J.PartialMap I (Fractional.root p)) := by
  rintro ⟨m⟩
  obtain ⟨x,hx,nx⟩ := m.live
  obtain ⟨_,phase⟩ := first (Y := Y) B.gr b hp sur
  have one : (1 : ZMod p).val = 1 := by simpa using ZMod.val_natCast_of_lt hp
  have ne : (1 : ZMod p) ≠ 0 := fun e => by rw [e,ZMod.val_zero] at one; contradiction
  apply nx
  conv_lhs => rw [← B.gr.total x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : b i = 1
  · have ph (v) : B.put i v ∈ part (B.gr.turn b) (Fractional.root p) :=
      (phase _).mpr ((B.gr.iff_inside b).mp (hi ▸ B.gr.inside b (B.into i v)))
    rw [← B.right]
    apply A.gr.ext
    intro j
    rw [map_zero,← A.right]
    suffices A.get j (m.f (B.put i (B.get i x))) = 0 by rw [this,map_zero]
    by_contra nz
    have eq := dis i.val j.val ((A.get j).comp (m.f.comp (B.put i))) (by
      intro v k y
      simp only [LinearMap.comp_apply,B.act,← r v,m.acts _ _ _ (ph _),l,A.read]) ⟨B.get i x,nz⟩
    exact ne (hi.symm.trans ((ker i).mpr (eq.symm ▸ j.property)))
  · rw [(phase x).mp hx i hi,map_zero]

include A B in
/-- Any order-p action with the indicated fixed inclusion works.
In particular it may be a prescribed generator of the original subgroup. -/
theorem compare_cut (dis : Distinct U L) (hp : p.Prime) (hy : Good Y)
    (b : T →+ ZMod p) (sur : Function.Surjective b) (ker : ∀ i, b i = 0 ↔ i.val ∈ S)
    {g : Aut X.V} (I : FixedCopy F.V g) (J : FixedCopy F.V (B.gr.turn b))
    (u : Inclusion U.V F.V) (l : ∀ v, I.j.f (u.f v) = A.j.f v)
    (r : ∀ v, J.j.f (u.f v) = B.j.f v) (R : PrimeRows F X I p) :
    ∃ Z : Obj, Good Z ∧ point Z = point Y ∧ ∃ e : ExtendsFixed g Z.V, Cyclic p e :=
  neighbor (J := J) R hp hy (B.gr.period b) (primitive hp.pos)
    (first (Y := Y) B.gr b hp.one_lt sur).1
    (apart A B dis hp.one_lt b sur ker I J u l r)

#print axioms apart
#print axioms compare_cut
end MonsterRoute.Canonical.Subdivision
