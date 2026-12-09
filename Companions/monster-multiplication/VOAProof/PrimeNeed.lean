import PrimePowerSeen

/-! Exactly where a divisor construction is used. The first two
applications have a known edge on an odd power. The internal prime
test at two has an opposite phase with no partial map to the source. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster Products Fractional Module
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

def Needed (X : Obj) (g : Aut X.V) (n : ℕ) : Prop :=
  Odd n ∨
  (∃ (i m : ℕ) (Y : Obj) (e : ExtendsFixed (g^i) Y.V), Odd i ∧ Good Y ∧ Cyclic m e) ∨
  (n = 2 ∧ ∃ (F Y : Obj) (z : Aut Y.V) (a : ℂ) (I : FixedCopy F.V g) (J : FixedCopy F.V z),
    Good Y ∧ part z a ≠ ⊥ ∧ ¬ Nonempty (J.PartialMap I a))

variable {X Y F U : Obj} {g : Aut X.V} {n : ℕ}

theorem Needed.edge (hy : Good Y) {e : ExtendsFixed g Y.V} (cy : Cyclic n e) : Needed X g n := by
  have h : ∃ e : ExtendsFixed (g^1) Y.V, Cyclic n e := by rw [pow_one];exact ⟨e,cy⟩
  obtain ⟨j,a⟩ := h
  exact Or.inr (Or.inl ⟨1,n,Y,j,odd_one,hy,a⟩)

variable [NeZero n] {L : Label n → LWModule U.V}

theorem SourceCover.opposite {L : Label n → LWModule (fixedTheory g)}
    (A : SourceCover (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L)
    (o : Ordinary (pack (fixedTheory g)) L) (su : StronglyRational (fixedTheory g))
    {z : Aut Y.V} {a : ℂ} (I : FixedCopy F.V g) (J : FixedCopy F.V z)
    (hy : Good Y) (live : part z a ≠ ⊥) (apart : ¬ Nonempty (J.PartialMap I a)) :
    ∃ x : Label n, x.1 ≠ 0 ∧ Seen (pack (fixedTheory g)) (L x) := by
  let t := fixedIn I
  have bij := fixedIn_bijective I
  let j := J.j.comp (t.inverse bij)
  have inv (u) : j.f (t.f u) = J.j.f u :=
    congrArg J.j.f ((LinearEquiv.ofBijective t.f bij).symm_apply_apply u)
  obtain ⟨y,my,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  obtain ⟨x,p,f,act,np,push,inj⟩ :=
    o.retract su (Products.Clifford.restrict j (adjointModule Y.V)) y ny
  refine ⟨x,fun zero => apart ?_,Y,j,hy,f,inj,push⟩
  let i : H n n := ⟨x,source.mpr zero⟩
  refine ⟨⟨(A.src.put i).comp p,fun u k v _ => ?_,y,my,
    fun h => np (A.src.inj i (h.trans (map_zero _).symm))⟩⟩
  have q : p (Y.V.smul (j.f (t.f u)) k v) =
      mode ((L x).isMod.YM (t.f u)) k (p v) := act _ _ _
  rw [inv] at q
  rw [LinearMap.comp_apply,q]
  refine (A.src.act i (t.f u) k (p v)).trans ?_
  rw [A.base]
  exact congrArg (fun b => X.V.smul b k (A.src.put i (p v))) (fixedIn_apply I u)

def SignWitness (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  Odd n ∨ ∃ (x : Label n) (i : ℕ), Odd i ∧ x.1 = i ∧ x.1*x.2 = 0 ∧ TopPair U (L x) (L (x+x))

theorem SourceCover.witness {L : Label n → LWModule (fixedTheory g)}
    (A : SourceCover (U:=pack (fixedTheory g)) (MonsterRoute.Reflection.original g) L)
    (hx : Good X) (ord : orderOf g = n) (hn : 1 < n)
    (b : BeforeExtension (pack (fixedTheory g)) L) (su : StronglyRational (fixedTheory g))
    (need : Needed X g n) : SignWitness (pack (fixedTheory g)) L := by
  rcases need with odd | ⟨i,m,Y,e,odd,hy,cy⟩ | ⟨two,F,Y,z,a,I,J,hy,live,apart⟩
  · exact Or.inl odd
  · obtain ⟨x,h,t⟩ := A.power_seen hx ord hn b su hy cy
    exact Or.inr ⟨x,i,odd,h,t.isotropic b.ordinary,t.top_pair b su⟩
  · obtain ⟨x,h,t⟩ := A.opposite b.ordinary su I J hy live apart
    have one : x.1 = (1:ℕ) := by
      have nz : x.1.val ≠ 0 := fun e => h (by rw [← ZMod.natCast_zmod_val x.1,e,Nat.cast_zero])
      have lt := x.1.val_lt
      rw [← ZMod.natCast_zmod_val x.1,show x.1.val = 1 by omega]
    exact Or.inr ⟨x,1,odd_one,one,t.isotropic b.ordinary,t.top_pair b su⟩

#print axioms SourceCover.witness
end MonsterRoute.Canonical.Subdivision
