import DoubleRigidity
import MoonAttainment

/-! Identify an order-two extension as soon as its odd summand is
identified with the integral twisted sector over the even algebra. -/
noncomputable section
namespace MonsterRoute.DoubleCover
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 600000
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
  {g : Aut V} {z : Aut W}
open VOA.Moonshine VOA.Moonshine.AutMonster VOA.Moonshine.LatticeTwisted Canonical
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem sq_of_order (o : orderOf g = 2) : g^2 = 1 := by rw [← o,pow_orderOf_eq_one]

structure MoonData (z : Aut W) where
  j : ExtendsFixed leechTheta W
  ord : orderOf z = 2
  even : ∀ x, z x = x ↔ x ∈ LinearMap.range j.f
  p : B →ₗ[ℂ] Tw
  range : LinearMap.range p = TP
  sign : ∀ x, p (z x) = -p x
  inj : ∀ x, z x = -x → p x = 0 → x = 0
  act : ∀ u n x, p (W.smul (j.f u) n x) = leechTwistedModule.YM u.val (2*n) (p x)

namespace MoonData
variable (D : MoonData z)

include D in
theorem sq : z^2 = 1 := sq_of_order D.ord

theorem jfix (u) : z (D.j.f u) = D.j.f u := (D.even _).mpr ⟨u,rfl⟩

theorem kill {x} (h : z x = x) : D.p x = 0 :=
  neg_fixed_zero _ ((D.sign x).symm.trans (congrArg D.p h))

def extract : B →ₗ[ℂ] SkewVP :=
  (LinearEquiv.ofInjective D.j.f D.j.inj).symm.toLinearMap.comp
    ((pos z).codRestrict _ fun x => (D.even _).mp (fixed D.sq x))

theorem extract_eq (x) : D.j.f (D.extract x) = pos z x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective D.j.f D.j.inj).apply_symm_apply
    ⟨_,(D.even _).mp (fixed D.sq x)⟩)

def pair : B →ₗ[ℂ] Vnat :=
  D.extract.prod (D.p.codRestrict TP fun x => D.range ▸ LinearMap.mem_range_self D.p x)

theorem on_even (u) : D.pair (D.j.f u) = (u,0) := by
  refine Prod.ext (D.j.inj ?_) (Subtype.ext (D.kill (D.jfix u)))
  exact (D.extract_eq _).trans (pos_eq (D.jfix u))

theorem bij : Function.Bijective D.pair := by
  constructor
  · suffices zero : ∀ x, D.pair x = 0 → x = 0 from
      fun x y h => sub_eq_zero.mp (zero _ ((map_sub D.pair x y).trans (sub_eq_zero.mpr h)))
    intro x h
    have a : D.extract x = 0 := congrArg Prod.fst h
    have b : D.p x = 0 := congrArg (fun v : Vnat => v.2.val) h
    have t := D.extract_eq x
    rw [a,map_zero] at t
    have e := split z x
    rw [← t,zero_add] at e
    exact D.inj x (e ▸ anti D.sq x) b
  · rintro ⟨u,v⟩
    have m : v.val ∈ LinearMap.range D.p := D.range.symm ▸ v.property
    obtain ⟨x,hx⟩ := m
    refine ⟨D.j.f u + neg z x,?_⟩
    rw [map_add,D.on_even]
    have a : D.extract (neg z x) = 0 :=
      D.j.inj ((D.extract_eq _).trans ((pos_zero (anti D.sq x)).trans (map_zero _).symm))
    have b : D.p (neg z x) = v.val := by
      change D.p (x - pos z x) = _
      rw [map_sub,D.kill (fixed D.sq x),sub_zero,hx]
    have e : D.pair (neg z x) = (0,v) := Prod.ext a (Subtype.ext b)
    rw [e]; simp

theorem parity (x) : D.pair (z x) = moonSign (D.pair x) := by
  refine Prod.ext (D.j.inj ?_) (Subtype.ext (D.sign x))
  change D.j.f (D.extract (z x)) = D.j.f (D.extract x)
  rw [D.extract_eq,D.extract_eq]
  change (2:ℂ)⁻¹ • (z x + z (z x)) = (2:ℂ)⁻¹ • (x + z x)
  rw [twice D.sq,add_comm]

theorem even_act (u n x) : D.pair (W.smul (D.j.f u) n x) =
    VnatVOA.smul (D.pair (D.j.f u)) n (D.pair x) := by
  rw [D.on_even,VnatVOA_smul_inl]
  refine Prod.ext (D.j.inj ?_) (Subtype.ext ?_)
  · change D.j.f (D.extract _) = D.j.f ((orbifoldVOA (Subgroup.zpowers leechTheta)).smul u n (D.extract x))
    rw [D.extract_eq,D.j.hom.map_smul,D.extract_eq]
    change (2:ℂ)⁻¹ • (W.smul (D.j.f u) n x + z (W.smul (D.j.f u) n x)) =
      W.smul (D.j.f u) n ((2:ℂ)⁻¹ • (x + z x))
    rw [z.map_smul',D.jfix,W.smul_smul_right,W.smul_add_right]
  · exact (D.act u n x).trans (mode_plusModule u n (D.pair x).2).symm

def matching : Match z moonSign where
  f := LinearEquiv.ofBijective D.pair D.bij
  vac := by
    change D.pair W.vacuum = _
    rw [← D.j.hom.map_vacuum,D.on_even]; rfl
  omega := by
    change D.pair W.conformalVector = _
    rw [← D.j.conformal,D.on_even]; rfl
  parity := D.parity
  acts := by
    intro u hu n x
    obtain ⟨a,rfl⟩ := (D.even u).mp hu
    exact D.even_act a n x

include D in
theorem identifies (sr : StronglyRational W) :
    ∃ j : Inclusion W VnatVOA, Function.Bijective j.f := by
  have ne : z ≠ 1 := fun h => by have t := D.ord; rw [h,orderOf_one] at t; contradiction
  obtain ⟨j,h,_⟩ := D.matching.rigid sr moon_good.2.1 D.sq ne
  exact ⟨j,h⟩

end MoonData
#print axioms MoonData.identifies
end MonsterRoute.DoubleCover
