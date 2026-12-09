import PrimeMirror
import PrimeGrading

/-! A single matched generating module identifies two cyclic supports,
including all their vertex products. This uses rigidity over the neutral
copy and needs no choice of products compatible across the two VOAs. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Products Fractional
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n]

/-- Realization of a support by a conformal extension. The grading is
by the labels in S, with the displayed projections and base action. -/
structure Copy (U X : Obj) (L : Label n → LWModule U.V) (S : AddSubgroup (Label n)) where
  j : Inclusion U.V X.V
  gr : Grading X.V S
  base : ∀ x, gr.toBlocks.In 0 x ↔ x ∈ LinearMap.range j.f
  put : ∀ i : S, (L i.val).carrier →ₗ[ℂ] X.A
  get : ∀ i : S, X.A →ₗ[ℂ] (L i.val).carrier
  left : ∀ i x, get i (put i x) = x
  right : ∀ i x, put i (get i x) = gr.p i x
  act : ∀ i u k v, put i (mode ((L i.val).isMod.YM u) k v) = X.V.smul (j.f u) k (put i v)
  read : ∀ i u k v, get i (X.V.smul (j.f u) k v) = mode ((L i.val).isMod.YM u) k (get i v)

namespace Copy
variable {U X Y : Obj} {L : Label n → LWModule U.V} {S T : AddSubgroup (Label n)}
    (A : Copy U X L S) (B : Copy U Y L T)

theorem injective (i) : Function.Injective (A.put i) := Function.LeftInverse.injective (A.left i)

theorem into (i v) : A.gr.toBlocks.In i (A.put i v) := by
  change A.gr.p i _ = _
  rw [← A.right,A.left]

def fixed (a : S →+ ZMod n) (ia : Function.Injective a) : FixedCopy U.V (A.gr.turn a) where
  j := A.j
  range x := by
    have t := A.gr.single a ia 0 x
    rw [map_zero,ZMod.val_zero,pow_zero,Products.fixed,A.base] at t
    exact t

def along {F : Obj} {z : Aut Y.V} (I : FixedCopy U.V z) (α : Inclusion F.V U.V)
    (sur : Function.Surjective α.f) : FixedCopy F.V z where
  j := I.j.comp α
  range x := by
    rw [I.range]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := sur u
      exact ⟨v,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨α.f u,rfl⟩

include A B

theorem compare (hx : Good X) (hy : Good Y) (hn : 1 < n)
    (a : S →+ ZMod n) (ia : Function.Injective a) (b : T →+ ZMod n) (ib : Function.Injective b)
    (i : S) (j : T) (hi : a i = 1) (hj : b j = 1)
    (α : Inclusion U.V U.V) (sur : Function.Surjective α.f)
    (f : (L i.val).carrier ≃ₗ[ℂ] (L j.val).carrier)
    (act : ∀ u k v, f (mode ((L i.val).isMod.YM u) k v) =
      mode ((L j.val).isMod.YM (α.f u)) k (f v)) : point X = point Y := by
  let m := (B.put j).comp (f.toLinearMap.comp (A.get i))
  have one : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hn
  have l := A.gr.single a ia i
  have r := B.gr.single b ib j
  rw [hi,one,pow_one] at l
  rw [hj,one,pow_one] at r
  apply same.mpr
  apply (A.fixed a ia).compare (along (B.fixed b ib) α sur) m _ _ _ hx.2.1 hy.2.1 hn
    (A.gr.period a) (B.gr.period b) (primitive (NeZero.pos n))
  · intro u k x
    change B.put j (f (A.get i (X.V.smul (A.j.f u) k x))) =
      Y.V.smul (B.j.f (α.f u)) k (B.put j (f (A.get i x)))
    rw [A.read,act,B.act]
  · exact fun x _ => (r _).mpr (B.into j _)
  · obtain ⟨x,h,nx⟩ := A.gr.live i
    refine ⟨x,(l x).mpr h,fun z => nx ?_⟩
    have t := (B.injective j) (z.trans (map_zero (B.put j)).symm)
    have u := f.injective (t.trans (map_zero f).symm)
    exact h.symm.trans (by rw [← A.right,u,map_zero])

/-- A cyclic support and its transpose have the same point whenever
the base admits the mirror. -/
theorem reflected (hx : Good X) (hy : Good Y) (hn : 1 < n)
    (a : S →+ ZMod n) (ia : Function.Bijective a)
    (b : T →+ ZMod n) (ib : Function.Injective b)
    (swap : ∀ i : S, ∃ j : T, j.val = i.val.swap ∧ b j = a i)
    (mirror : Mirror U L) : point X = point Y := by
  obtain ⟨i,hi⟩ := ia.2 1
  obtain ⟨j,eq,hj⟩ := swap i
  obtain ⟨α,sur,all⟩ := mirror
  have transfer (x y : Label n) (e : y = x.swap) :
      ∃ f : (L x).carrier ≃ₗ[ℂ] (L y).carrier, ∀ u k v,
        f (mode ((L x).isMod.YM u) k v) = mode ((L y).isMod.YM (α.f u)) k (f v) := by
    subst y
    exact all x
  obtain ⟨f,act⟩ := transfer _ _ eq
  exact A.compare B hx hy hn a ia.1 b ib i j hi (hj.trans hi) α sur f act

#print axioms compare
#print axioms reflected
end Copy
end MonsterRoute.Canonical.Subdivision
