import TransverseRoute
import KnownPower

/-! The remaining general input concerns only ordinary comparison and
labelled presentations of existing cyclic extensions. No mixed VOA
or prospective mixed row occurs in this statement. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional OppositeTensor
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C] [Abelian C]
    {R : Realization W C} {S : SimpleScalars C} (K : OrdinaryComparison R S)

/-- The model choices agree on invertible objects. -/
def Consistent : Prop := ∀ X x, K.rep X (R.model X x)

/-- A labelled presentation of a given extension. -/
def Presents (N : ℕ) [NeZero N] : Prop :=
  ∀ (Y : Obj), Good Y → ∀ z : Aut Y.V, orderOf z=N → ∀ I : FixedCopy W z,
    ∃ (A : Phases C (ZMod N)) (a : A.Onto) (B : Phases.Axis A a R Y.V),
      B.Marked z ∧ (∀ u, B.split.put 0 (B.base u) = I.j.f u) ∧ K.UnitLaw B

def OrdinaryInput (W : VertexOperatorAlgebra D) (N : ℕ) [NeZero N] : Prop :=
  ∃ (C : Type 1) (_c : Category.{0} C) (_m : MonoidalCategory C)
    (_b : BraidedCategory C) (_e : Balanced C) (_ab : Abelian C)
    (R : Realization W C) (S : SimpleScalars C) (K : OrdinaryComparison R S)
    (s : Scalars R), s.value=S.value ∧ Consistent K ∧ Presents K N

variable {N m k : ℕ} [NeZero N] {g q : Aut leechVOA}
    {R' : Realization (fixedTheory g) C} {A : Phases C (ZMod N)} {a : A.Onto}
    (B : Phases.Axis A a R' leechVOA) (base : ∀ u, B.split.put 0 (B.base u) = u.val)
    {K' : OrdinaryComparison R' S} {Y : Obj} {z : Aut Y.V} {e : ExtendsFixed q Y.V}

include base in
theorem old_read (models : Presents K' N) (y : Good Y) (o : orderOf z = N)
    (I : FixedCopy (fixedTheory g) z) (above : overBase (X := pack leechVOA) (Y := Y) e I) (cy : Cyclic m e)
    (d : m ∣ N) (eq : g^k=q) :
    ∃ (P : Phases C (ZMod N)) (p : P.Onto) (i : ZMod N),
      (∀ j, Channels.phase (P.row p R' j).h = 1) ∧ Nonempty (B.Known (P.row p R' i) g k) := by
  subst q
  obtain ⟨P,p,Z,_,u,_⟩ := models Y y z o I
  obtain ⟨m1,ord,w,b,pr,ow,fix,sec⟩ := cy
  obtain ⟨t,T,incl⟩ := first_over (X:=pack leechVOA) (Y:=Y) (e:=e) m1 pr ow fix (sec 1 (by decide) m1)
  obtain ⟨x,_,nx⟩ := T.live
  obtain ⟨i,v,n⟩ : ∃ i v, T.p (Z.split.put i v) ≠ 0 := by
    by_contra! h
    exact nx (by rw [← Z.split.total x,map_sum];exact Finset.sum_eq_zero fun j _ => h j _)
  refine ⟨P,p,i,Z.integral_old,⟨⟨m,by omega,d,by rw [← ord,pow_orderOf_eq_one],
    t,T.p.comp (Z.split.put i),⟨v,n⟩,?_⟩⟩⟩
  intro b l v
  have f : g b.val = b.val := b.property _ (Subgroup.mem_zpowers _)
  have h : (g^k) b.val = b.val := by
    have e := power (show b.val ∈ part g 1 from mem.mpr (by rw [f,one_smul])) k
    rwa [one_pow,one_smul] at e
  let c : (orbifold (Subgroup.zpowers (g^k))).carrier := ⟨b.val,fixed_mem _ h⟩
  erw [LinearMap.comp_apply,← Z.old_action,u,above b c rfl,← incl,T.intertwine,base]
  change t.twist.YM b.val ((m:ℤ)*l) _ = t.twist.YM b.val (l*m) _
  rw [mul_comm]
  rfl

#print axioms old_read
end MonsterRoute.Canonical.Quartic
