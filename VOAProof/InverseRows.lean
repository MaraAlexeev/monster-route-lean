import DualSimple
import OneTurn
import MiddleReading


/-! Recognition of the inverse row. The actual graded dual twist
is simple, has the same lowest weight and pairs every nonzero
homogeneous vector to one against a vector in the opposite row. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

variable {B : Type} [AddCommGroup B] [Module ℂ B] {U : VertexOperatorAlgebra B}
    (R : OrdVModule U M)

open Fractional Canonical
variable {g h : Aut V} {n : ℕ} [NeZero n] (s : Sample g n)
    (L : OrdVModule U s.carrier) (per : g^n = 1) (wt : L.weight = s.twist.weight)

theorem detects {w : ℂ} {x : M} (hx : x ∈ R.weight w) (ne : x ≠ 0) :
    ∃ f ∈ RestrictedDual.weight R w, pair R f x = 1 := by
  obtain ⟨a,ha⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show (⟨x,hx⟩ : R.weight w) ≠ 0 from fun e => ne (congrArg Subtype.val e))
  exact ⟨injAt R w a,⟨a,rfl⟩,(dualPairing_lof_self R hx a).trans ha⟩

omit [NeZero n] in
include wt in
theorem dual_bottom (w : ℂ) (live : RestrictedDual.weight L w ≠ ⊥) : s.w.re ≤ w.re := by
  apply s.low
  rw [← wt]
  intro zero
  apply live
  apply le_bot_iff.mp
  rintro _ ⟨a,rfl⟩
  have eq : a = 0 := by
    apply LinearMap.ext
    intro x
    have e : x = 0 := Subtype.ext (by change x.val = (0:s.carrier); simpa only [Submodule.mem_bot] using (show x.val ∈ (⊥ : Submodule ℂ s.carrier) from zero.le x.property))
    rw [e,map_zero,map_zero]
  rw [eq,map_zero]
  exact Submodule.zero_mem _

include per wt in
theorem dual_sample :
    ∃ t : Sample g⁻¹ n, ∃ f : t.carrier ≃ₗ[ℂ] RestrictedDual L,
      ∀ u k x, f (t.twist.YM u k x) = field L s.twist u k (f x) := by
  obtain ⟨a,ha,one⟩ := detects L (w := s.w) (x := s.x) (by rw [wt];exact s.mem) s.ne
  have ne : a ≠ 0 := fun e => by simp [e] at one
  exact ⟨⟨RestrictedDual L,dualTwist L s.twist per wt,
    dual_simple L s.twist per wt s.simple,s.w,dual_bottom s L wt,a,ha,ne⟩,
    LinearEquiv.refl ℂ _,fun _ _ _ => rfl⟩

include per wt in
theorem inverse_equiv (sv : Good (pack V)) (inv : h = g⁻¹) (t : Sample h n) :
    ∃ f : t.carrier ≃ₗ[ℂ] RestrictedDual L,
      ∀ u k x, f (t.twist.YM u k x) = field L s.twist u k (f x) := by
  subst h
  obtain ⟨d,b,hb⟩ := dual_sample s L per wt
  obtain ⟨a,ha⟩ := one_twist (X := pack V) sv (g := g⁻¹) (NeZero.pos n)
    (by rw [inv_pow,per,inv_one]) t d
  exact ⟨a.trans b,fun u k x => (congrArg b (ha u k x)).trans (hb u k _)⟩

#print axioms inverse_equiv
end MonsterRoute.Opposite
end


/-! Restrict the inverse-twist identification to the common algebra.
Its ordinary action is exactly LeanVOA's contragredient action. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
open PowerSectors PowerSectors.Desc VOA.LogTensor
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n i j : ℕ} [NeZero n]
    (s : Sample (g^i) n) (t : Sample (g^j) n)
local notation "pos" => (NeZero.pos n)
local notation "U" => (orbifoldVOA (Subgroup.zpowers g))
local notation "X" => (fixedRow s pos)
local notation "Y" => (fixedRow t pos)

theorem pair_value {B M : Type} [AddCommGroup B] [Module ℂ B] [AddCommGroup M] [Module ℂ M]
    {W : VertexOperatorAlgebra B} (R : OrdVModule W M) (x f) :
    dualPairing R x f = pair R f x := rfl

theorem fixed_dual (per : g^n = 1) (u : (orbifold (Subgroup.zpowers g)).carrier)
    (k : ℤ) (f : RestrictedDual X) :
    field X s.twist u.val (k*n) f = mode (YMdual X u) k f := by
  have pi : (g^i)^n = 1 := by rw [pow_right_comm,per,one_pow]
  refine DoubleCover.by_grade U
    (fun y => field X s.twist y.val (k*n) f = mode (YMdual X y) k f) ?_ ?_ u
  · intro p y dy
    have grade := (sourceInclusion g).grade p dy
    apply restrictedDual_ext_of_pairing
    intro w x hx
    rw [dualPairing_mode_dualAdj X dy k f hx,dualAdj_clean X dy k hx]
    rw [pair_value,pair_value]
    change pair X (field X s.twist ((sourceInclusion g).f y) (k*n) f) x = _
    rw [adjoint X s.twist pi rfl _ _ grade _ (p.toNat+1) (by omega),
      VOA.Huang.LiRegular.negOnePow_eq_zpow,map_smul,map_sum,smul_eq_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [H,LinearMap.smul_apply,← powers_along (sourceInclusion g),map_smul,Pi.smul_apply,LinearMap.smul_apply,
      show idx n p (k*n) a = (2*p-k-2-a)*n by unfold idx;ring]
    rw [show mode ((X).YM (((U).L 1 ^ a) y)) (2*p-k-2-a) = _ from
      restricted_mode (s := s) (((U).L 1 ^ a) y) (2*p-k-2-a)]
    rfl
  intro a b h r
  simp only [Submodule.coe_add,map_add,Pi.add_apply,LinearMap.add_apply,mode] at *
  rw [h,r]
  rfl

structure Identification where
  iso : t.carrier ≃ₗ[ℂ] RestrictedDual X
  intertwine : ∀ u k x, iso (t.twist.YM u k x) = field X s.twist u k (iso x)

theorem identify (sv : Good (pack V)) (per : g^n = 1) (inv : g^j = (g^i)⁻¹) :
    Nonempty (Identification s t) := by
  obtain ⟨a,h⟩ := inverse_equiv s X (by rw [pow_right_comm,per,one_pow]) rfl sv inv t
  exact ⟨⟨a,h⟩⟩

def Identification.hom (D : Identification s t) (per : g^n = 1) :
    (Y).toWeakModule.Hom (contragredientModule X).toWeakModule where
  toLinearMap := D.iso.toLinearMap
  map_act := by
    intro u k x
    change D.iso (mode (restrictedY t u) k x) = mode (YMdual X u) k (D.iso x)
    rw [restricted_mode,D.intertwine,fixed_dual s per]

#print axioms identify
#print axioms Identification.hom
end MonsterRoute.Opposite
end
