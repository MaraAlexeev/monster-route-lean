import VOA.Moonshine.LatticeMorphRigid
import Reverse
import VOA.Moonshine.TrialityTheta

/-! No additional common states can be detected by any homomorphism
of modules for the shared algebra. The proof uses the commuting zero modes. -/
noncomputable section
namespace MonsterRoute
open VOA VOA.Moonshine VOA.LatGen VOA.CartanLattices
set_option maxHeartbeats 800000

def CommonOnly {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} (e : ExtendsFixed g W) : Prop :=
  ∀ f : A →ₗ[ℂ] B, (∀ u n x, f (V.smul u.val n x) = W.smul (e.f u) n (f x)) →
    ∀ x, f x ∈ LinearMap.range e.f

namespace Neighbour

theorem match_charge (x : triple.carrier) (v : N)
    (h : ∀ a : K, F a.val x = pair (intoShift a) v) : v ∈ LinearMap.range intoShift := by
  have sep (y : triple.carrier) : F y (v.val - (30:ℤ) • x) = 0 := by
    let a : K := ⟨(30:ℤ) • y,by
      change 30 ∣ F diagonal ((30:ℤ) • y)
      rw [map_smul,smul_eq_mul]; exact dvd_mul_right _ _⟩
    have t := scale (intoShift a) v
    rw [← h] at t
    change F ((30:ℤ) • y) x * 900 = F ((30:ℤ) • (30:ℤ) • y) v.val at t
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at t
    rw [map_sub,map_smul,smul_eq_mul]
    linarith
  have eq : v.val = (30:ℤ) • x := by
    by_contra ne
    exact (ne_of_gt (copies_pos e8_posDef 3 _ (sub_ne_zero.mpr ne))) (sep _)
  rw [← kernel,LinearMap.mem_ker,degree_num x 0 v (by rw [num,zero_smul,add_zero,eq]),Int.cast_zero]

theorem left_current (a : K) : left.f (hSt common a) = hSt triple a.val :=
  latMorphC_hSt common triple K.subtype _ (latCob_zero common triple K.subtype) common_pos a

theorem right_current (a : K) : right.f (hSt common a) = hSt lattice (intoShift a) :=
  latMorphC_hSt common lattice intoShift _ (latCob_zero common lattice intoShift) common_pos a

theorem only_shared (f : LatModuleGen triple →ₗ[ℂ] LatModuleGen lattice)
    (h : ∀ a : K, ∀ x, f ((start 3).smul (hSt triple a.val) 0 x) =
      shiftedVOA.smul (hSt lattice (intoShift a)) 0 (f x))
    (x) : f x ∈ LinearMap.range right.f := by
  classical
  rw [eq_sum_coordEα triple x,map_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  apply (mem_range_latMorph_iff common lattice intoShift common_pos pos into_iso
    (common_rank.trans ((show triple.rank = 24 from e8_power_rank 3).trans rank.symm)) _).mpr
  intro v hv
  by_contra ne
  apply hv
  apply match_charge b v
  intro a
  let t := latStateGen triple (coordEα triple b x) b
  have eq := h a t
  change f ((latticeVOAGen triple (copies_even e8_even 3) (copies_pos e8_posDef 3)).smul
    (hSt triple a.val) 0 (latStateGen triple _ b)) =
      (latticeVOAGen lattice even pos).smul (hSt lattice (intoShift a)) 0 (f t) at eq
  rw [smul_hSt_zero_latStateGen,map_smul] at eq
  have m := congrArg (coordEα lattice v) eq
  rw [map_smul] at m
  have q := m.trans (coordEα_smul_hSt_zero lattice even pos (intoShift a) v (f t))
  exact Int.cast_injective (α := ℂ) (smul_left_injective ℂ ne q)

theorem shift_separated : CommonOnly shiftEmbedding := by
  intro f h x
  let b := LinearEquiv.ofBijective intoLeech.f voa_bijective
  let p := b.symm.toLinearMap.comp f
  have ep (y) : intoLeech.f (p y) = f y := b.apply_symm_apply _
  have cond (a : K) (y) : p ((start 3).smul (hSt triple a.val) 0 y) =
      shiftedVOA.smul (hSt lattice (intoShift a)) 0 (p y) := by
    obtain ⟨u,hu⟩ := common_onto (hSt common a)
    have l : u.val = hSt triple a.val :=
      (left.factor_apply (forgetFixed principalShift) in_left u).symm.trans
        ((congrArg left.f hu).trans (left_current a))
    have r : shiftEmbedding.f u = intoLeech.f (hSt lattice (intoShift a)) :=
      congrArg intoLeech.f ((congrArg right.f hu).trans (right_current a))
    apply intoLeech.inj
    rw [ep,intoLeech.hom.map_smul,ep,← l,← r]
    exact h u 0 y
  obtain ⟨a,ha⟩ := only_shared p cond x
  obtain ⟨u,rfl⟩ := common_onto a
  exact ⟨u,(congrArg intoLeech.f ha).trans (ep x)⟩

#print axioms shift_separated
end Neighbour
end MonsterRoute
