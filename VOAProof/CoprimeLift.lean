import CentralizerLift
import GeneratorPower

/-! A symmetry of coprime order commuting with a cyclic turn lifts with
its exact order. Together with the dual it cuts out the original common
fixed algebra as a single cyclic fixed algebra in the successor. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {g h : Aut X.V} {z H : Aut Y.V} {n m : ℕ}
  {e : ExtendsFixed g Y.V}

def agrees (e : ExtendsFixed g Y.V) (h : Aut X.V) (H : Aut Y.V) : Prop :=
  ∀ u v : (orbifold (Subgroup.zpowers g)).carrier, h u.val = v.val → H (e.f u) = e.f v

theorem agrees.pow (comm : Commute g h) (a : agrees e h H) (k : ℕ) :
    agrees e (h^k) (H^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact fun u v t => congrArg e.f (Subtype.ext t)
  | succ k ih =>
    rw [pow_succ',pow_succ']
    intro u v t
    have fx : g u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
    have f : g ((h^k) u.val) = (h^k) u.val := by
      rw [← Aut.mul_apply,(comm.pow_right k).eq,Aut.mul_apply,fx]
    let w : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g f⟩
    rw [Aut.mul_apply,ih u w rfl]
    exact a w v t

theorem lift_coprime (hx : Good X) (hy : Good Y) (cy : Cyclic n e)
    (comm : Commute g h) (oh : orderOf h = m) (hm : 1 < m) (cop : n.Coprime m) :
    ∃ z H : Aut Y.V, orderOf z = n ∧ orderOf H = m ∧ Commute z H ∧
      (∀ x, z x = x ↔ x ∈ LinearMap.range e.f) ∧ agrees e h H := by
  obtain ⟨hn,og,z,a,pr,oz,fix,sec⟩ := cy
  have pn : 0 < n := by omega
  have gp : g^n = 1 := by rw [← og,pow_orderOf_eq_one]
  have zp : z^n = 1 := by rw [← oz,pow_orderOf_eq_one]
  have hp : h^m = 1 := by rw [← oh,pow_orderOf_eq_one]
  obtain ⟨T,c,t⟩ := lift_over hx hy gp hn pr oz fix (sec 1 (by decide) hn) h comm
  have aT : agrees e h T := t
  have tp : (T^m)^n = 1 := kernel_period hy.2.1.simple pn zp (c.pow_right m) (by
    intro x fx
    obtain ⟨u,rfl⟩ := (fix x).mp fx
    exact aT.pow comm m u u (by rw [hp]; rfl))
  obtain ⟨k,hk⟩ := undo_unit hm cop hp
  let B := (T^n)^k
  have b : agrees e h B := hk ▸ (aT.pow comm n).pow (comm.pow_right n) k
  have per : B^m = 1 := by
    unfold B
    rw [← pow_mul,mul_comm k m,pow_mul,← pow_mul T,mul_comm n m,pow_mul,tp,one_pow]
  refine ⟨z,B,oz,Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr per) ?_,
    (c.pow_right n).pow_right k,fix,b⟩
  let d := orderOf B
  have triv : (h^d)^n = 1 := kernel_period hx.2.1.simple pn gp (comm.pow_right d) (by
    intro x fx
    have f : g ((h^d) x) = (h^d) x := by
      rw [← Aut.mul_apply,(comm.pow_right d).eq,Aut.mul_apply,fx]
    let u : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g fx⟩
    let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g f⟩
    have q := b.pow comm d u v rfl
    rw [show B^d = 1 from pow_orderOf_eq_one B] at q
    exact congrArg Subtype.val (e.inj q.symm))
  rw [← pow_mul] at triv
  exact cop.symm.dvd_of_dvd_mul_right (oh ▸ orderOf_dvd_iff_pow_eq_one.mpr triv)

section
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {s t : Aut V}

theorem product_fixed (comm : Commute s t) (os : orderOf s = n) (ot : orderOf t = m)
    (hn : 1 < n) (hm : 1 < m) (cop : n.Coprime m) (x) :
    (s*t) x = x ↔ s x = x ∧ t x = x := by
  have sp : s^n = 1 := by rw [← os,pow_orderOf_eq_one]
  have tp : t^m = 1 := by rw [← ot,pow_orderOf_eq_one]
  obtain ⟨i,hi⟩ := undo_unit hn cop.symm sp
  obtain ⟨j,hj⟩ := undo_unit hm cop tp
  constructor
  · intro f
    have a := aut_fixed_power (aut_fixed_power f m) i
    have b := aut_fixed_power (aut_fixed_power f n) j
    rw [comm.mul_pow,tp,mul_one,hi] at a
    rw [comm.mul_pow,sp,one_mul,hj] at b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    rw [Aut.mul_apply,b,a]
end

/-- The inclusion uses the given source coordinates on every common state. -/
def overBase {t : Aut X.V} (e : ExtendsFixed g Y.V)
    (I : FixedCopy (fixedTheory t) z) : Prop :=
  ∀ (x : (orbifold (Subgroup.zpowers t)).carrier)
    (y : (orbifold (Subgroup.zpowers g)).carrier), x.val = y.val → I.j.f x = e.f y

/-- The common source is the fixed algebra of the product turn.
The resulting copy is fixed exactly by the product of the dual and the lift. -/
theorem common_copy_over (hx : Good X) (hy : Good Y) (cy : Cyclic n e)
    (comm : Commute g h) (oh : orderOf h = m) (hm : 1 < m) (cop : n.Coprime m) :
    ∃ w : Aut Y.V, orderOf w = n*m ∧ ∃ I : FixedCopy (fixedTheory (g*h)) w, overBase e I := by
  obtain ⟨z,H,oz,oH,c,fix,a⟩ := lift_coprime hx hy cy comm oh hm cop
  have fs := product_fixed comm cy.2.1 oh cy.1 hm cop
  have ft := product_fixed c oz oH cy.1 hm cop
  have inside (u) : (forgetFixed (g*h)).f u ∈ LinearMap.range (forgetFixed g).f := by
    have m : (g*h) u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
    exact ⟨⟨u.val,fixed_mem g ((fs _).mp m).1⟩,rfl⟩
  let j := (forgetFixed g).factor (forgetFixed (g*h)) inside
  have val (u) : (j.f u).val = u.val := (forgetFixed g).factor_apply _ inside u
  refine ⟨z*H,by rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [oz,oH]),oz,oH],
    ⟨⟨e.comp j,fun x => ?_⟩,fun u v eq =>
      congrArg e.f (Subtype.ext ((val u).trans eq) : j.f u = v)⟩⟩
  rw [ft,fix]
  constructor
  · rintro ⟨⟨u,rfl⟩,held⟩
    have gu : g u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
    have f : g (h u.val) = h u.val := by rw [← Aut.mul_apply,comm.eq,Aut.mul_apply,gu]
    let v : (orbifold (Subgroup.zpowers g)).carrier := ⟨_,fixed_mem g f⟩
    have hu : h u.val = u.val := congrArg Subtype.val (e.inj ((a u v rfl).symm.trans held))
    let t : (orbifold (Subgroup.zpowers (g*h))).carrier :=
      ⟨u.val,fixed_mem _ ((fs _).mpr ⟨gu,hu⟩)⟩
    exact ⟨t,congrArg e.f (Subtype.ext (val t) : j.f t = u)⟩
  · rintro ⟨u,rfl⟩
    have m : (g*h) u.val = u.val := u.property _ (Subgroup.mem_zpowers _)
    exact ⟨⟨j.f u,rfl⟩,a _ _ (by rw [val]; exact ((fs _).mp m).2)⟩

theorem common_copy (hx : Good X) (hy : Good Y) (cy : Cyclic n e)
    (comm : Commute g h) (oh : orderOf h = m) (hm : 1 < m) (cop : n.Coprime m) :
    ∃ w : Aut Y.V, orderOf w = n*m ∧ Nonempty (FixedCopy (fixedTheory (g*h)) w) := by
  obtain ⟨w,ord,I,_⟩ := common_copy_over hx hy cy comm oh hm cop
  exact ⟨w,ord,⟨I⟩⟩

#print axioms common_copy_over
#print axioms lift_coprime
#print axioms common_copy
end MonsterRoute.Canonical
