import StripComparison
import SourceTower

/-! A criterion entirely on the original algebra and its two generator
twists. Any nonzero component in the integral part works. The phase in
the other successor, its order and all mixed products are recovered. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Obj} {g h t : Aut X.V} {z : Aut Y.V} {w : Aut Z.V} {n m : ℕ}
  {e : ExtendsFixed g Y.V} {j : ExtendsFixed h Z.V}

/-- Read an ordinary state fixed by g in a generator twist of h.
There is no successor, dual grading, sign or mixed twist in the data. -/
def Passage (g h t : Aut X.V) (m : ℕ) (N : Inclusion (fixedTheory t) (fixedTheory t)) : Prop :=
  ∃ (s : Sample h m) (f : X.A →ₗ[ℂ] s.carrier),
    (∀ x, f x ∈ integral s.twist) ∧
    (∀ (u : (orbifold (Subgroup.zpowers t)).carrier) i x, f (X.V.smul u.val i x) =
      s.twist.YM (N.f u).val ((m:ℤ)*i) (f x)) ∧
    ∃ a : ℂ, IsPrimitiveRoot a m ∧ ∃ x, g x = x ∧ h x = a • x ∧ f x ≠ 0

def Crossing (g h t : Aut X.V) (n m : ℕ) : Prop :=
  ∃ N O : Inclusion (fixedTheory t) (fixedTheory t), Function.LeftInverse O.f N.f ∧ Function.RightInverse O.f N.f ∧
    Passage (X := X) g h t m N ∧ Passage (X := X) h g t n O

theorem Passage.translate {N : Inclusion (fixedTheory t) (fixedTheory t)}
    (P : Passage (X := X) g h t m N) (hx : Good X) (cj : Cyclic m j)
    (A : SourceTower e h t z) (B : SourceTower j g t w) :
    ∃ (a : ℂ) (F : Y.A →ₗ[ℂ] Z.A), IsPrimitiveRoot a m ∧
      (∀ u i x, F (Y.V.smul (A.base.j.f u) i x) = Z.V.smul (B.base.j.f (N.f u)) i (F x)) ∧
      ∃ x ∈ part z a, F x ≠ 0 := by
  obtain ⟨s,f,into,act,a,pa,x,gx,hx',ne⟩ := P
  obtain ⟨q,inj,eq⟩ := insert_sample hx cj s
  obtain ⟨y,hy,r⟩ := A.old a x gx hx'
  refine ⟨a,q.comp (f.comp A.read),pa,?_,y,hy,?_⟩
  · intro u i v
    obtain ⟨t,vt,bt⟩ := B.inside (N.f u)
    simp only [LinearMap.comp_apply,A.act,act,vt,bt,eq _ _ _ (into _)]
  · simp only [LinearMap.comp_apply,r]
    exact fun zero => ne (inj _ (into _) zero)

/-- The isomorphism is constructed on all products of both successors. -/
theorem crossing_identifies (hx : Good X) (hy : Good Y) (hz : Good Z)
    (cy : Cyclic n e) (cj : Cyclic m j) (comm : Commute g h) (cop : n.Coprime m)
    (P : Crossing (X := X) g h (g*h) n m) :
    ∃ f : Inclusion Y.V Z.V, Function.Bijective f.f := by
  obtain ⟨N,O,left,right,forward,back⟩ := P
  obtain ⟨z,oz,⟨A⟩⟩ := source_tower hx hy cy comm cj.2.1 cj.1 cop rfl
  obtain ⟨w,ow,⟨B⟩⟩ := source_tower hx hz cj comm.symm cy.2.1 cy.1 cop.symm comm.eq
  obtain ⟨a,F,pa,act,live⟩ := forward.translate hx cj A B
  obtain ⟨b,G,pb,act',live'⟩ := back.translate hx cy B A
  let J : FixedCopy (fixedTheory (g*h)) w :=
    ⟨B.base.j.comp N,fun x => by
      rw [B.base.range]
      exact ⟨fun ⟨u,hu⟩ => ⟨O.f u,(congrArg B.base.j.f (right u)).trans hu⟩,
        fun ⟨u,hu⟩ => ⟨N.f u,hu⟩⟩⟩
  let L : A.base.PartialMap J a := ⟨F,fun u i x _ => act u i x,live⟩
  let K : J.PartialMap A.base b :=
    ⟨G,fun u i x _ => by
      change G (Z.V.smul (B.base.j.f (N.f u)) i x) = _
      rw [act',left u],live'⟩
  obtain ⟨f,bij,_⟩ := A.base.coprime_compare J cop.symm (lt_trans zero_lt_one cj.1)
    (lt_trans zero_lt_one cy.1) pa pb hy.2.1 hz.2.1
    (by rw [mul_comm,← oz,pow_orderOf_eq_one]) (by rw [← ow,pow_orderOf_eq_one]) L K
  exact ⟨f,bij⟩

#print axioms crossing_identifies
end MonsterRoute.Canonical
