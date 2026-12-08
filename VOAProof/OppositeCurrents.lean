import CurrentReflection
import Currents

/-! Derive the root triple directly from charges and two nonzero
second poles. The zero-charge weight-one plane has no other currents
when the original fixed algebra has no currents. -/
noncomputable section
namespace MonsterRoute.Reflection
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [Module ℂ A] {W : VertexOperatorAlgebra A}

structure Plane (W : VertexOperatorAlgebra A) where
  h : W.grading 1
  k : W.grading 1
  e : W.grading 1
  f : W.grading 1
  he : ⁅h,e⁆ = (2:ℂ) • e
  hf : ⁅h,f⁆ = (-2:ℂ) • f
  ke : ⁅k,e⁆ = 0
  kf : ⁅k,f⁆ = 0
  span : ∀ x : W.grading 1, ⁅h,x⁆ = 0 → ⁅k,x⁆ = 0 → ∃ a b : ℂ, x = a • h + b • k
  cross : W.smul h 1 k = 0
  norm : W.smul k 1 k ≠ 0
  pair : W.smul e 1 f ≠ 0

private theorem pole (u v x : W.grading 1) :
    W.smul (⁅u,v⁆ : W.grading 1) 1 x + W.smul v 1 (⁅u,x⁆ : W.grading 1) = 0 := by
  have hv : W.smul v 1 x ∈ W.grading 0 := W.smul_mem_grading v.property x.property 1
  rw [W.vacuum_grade,Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  exact (zeroMode_one_leibniz (W := W) u 1 v x).symm.trans (by
    rw [← hc,map_smul,zeroMode_one_vacuum,smul_zero])

namespace Plane
variable (p : Plane W)

theorem bracket : ∃ a : ℂ, a ≠ 0 ∧ ⁅p.f,p.e⁆ = a • p.h := by
  have h : ⁅p.h,⁅p.f,p.e⁆⁆ = 0 := by
    rw [leibniz_lie,p.hf,p.he,smul_lie,lie_smul,neg_smul,neg_add_cancel]
  have k : ⁅p.k,⁅p.f,p.e⁆⁆ = 0 := by
    rw [leibniz_lie,p.kf,p.ke,zero_lie,lie_zero,add_zero]
  obtain ⟨a,b,eq⟩ := p.span _ h k
  have fk : ⁅p.f,p.k⁆ = 0 := by rw [← lie_skew,p.kf,neg_zero]
  have fh : ⁅p.f,p.h⁆ = (2:ℂ) • p.f := by rw [← lie_skew,p.hf,neg_smul,neg_neg]
  have t := pole p.f p.e p.k
  rw [eq,fk] at t
  change W.smul (a • p.h.val + b • p.k.val) 1 p.k + W.smul p.e 1 0 = 0 at t
  rw [W.smul_add_left,W.smul_smul_left,W.smul_smul_left,p.cross,smul_zero,zero_add,
    W.smul_zero_right,add_zero] at t
  have bz := (smul_eq_zero.mp t).resolve_right p.norm
  rw [bz,zero_smul,add_zero] at eq
  refine ⟨a,?_,eq⟩
  intro z
  have v := pole p.f p.e p.h
  rw [eq,z,zero_smul,fh] at v
  change W.smul 0 1 p.h + W.smul p.e 1 ((2:ℂ) • p.f.val) = 0 at v
  rw [W.smul_zero_left,zero_add,W.smul_smul_right] at v
  exact smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) p.pair v

private theorem fixes (v : W.grading 1) : W.zeroMode v 1 W.conformalVector = 0 := by
  rw [← Screening.screening_eq_zeroMode]
  exact Screening.screening_conformalVector W v.property

theorem roots : ∃ r : Roots W, r.h = p.h.val ∧ r.k = p.k.val := by
  obtain ⟨a,nz,eq⟩ := p.bracket
  let b := a⁻¹ • p.f
  have hb : ⁅p.h,b⁆ = (-2:ℂ) • b := by
    unfold b
    rw [lie_smul,p.hf,smul_comm]
  have eh : ⁅p.e,p.h⁆ = (-2:ℂ) • p.e := by rw [← lie_skew,p.he,neg_smul]
  have bh : ⁅b,p.h⁆ = (2:ℂ) • b := by rw [← lie_skew,hb,neg_smul,neg_neg]
  have be : ⁅b,p.e⁆ = p.h := by
    unfold b
    rw [smul_lie,eq,inv_smul_smul₀ nz]
  have ek : ⁅p.e,p.k⁆ = 0 := by rw [← lie_skew,p.ke,neg_zero]
  have bk : ⁅b,p.k⁆ = 0 := by unfold b; rw [← lie_skew,lie_smul,p.kf,smul_zero,neg_zero]
  exact ⟨⟨p.h,p.k,p.e,b,
    root_locally_nil W p.h p.e 2 (by norm_num) (congrArg Subtype.val p.he),
    root_locally_nil W p.h b (-2) (by norm_num) (congrArg Subtype.val hb),
    fixes p.e,fixes b,congrArg Subtype.val eh,congrArg Subtype.val bh,
    congrArg Subtype.val be,congrArg Subtype.val (lie_self p.e),
    congrArg Subtype.val (lie_self b),congrArg Subtype.val ek,congrArg Subtype.val bk⟩,rfl,rfl⟩

end Plane
#print axioms Plane.bracket
#print axioms Plane.roots
end MonsterRoute.Reflection
