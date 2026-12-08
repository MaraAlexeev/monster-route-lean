import SeedFields

/-! The Virasoro field is among the old insertions. Its zeroth and
first products on reconstructed fields give translation and grading. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA VOA.Reconstruction Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {S : Set (FormalDist (End ℂ A))}

structure Stress (S : Set (FormalDist (End ℂ A))) (vac : A) (T : End ℂ A) where
  unit : ∃ a ∈ S, a 0 vac = vac ∧ a = 1
  w : FormalDist (End ℂ A)
  supplied : w ∈ S
  translation : mode w 0 = T
  c : ℂ
  vir : ∀ m n : ℤ, ⁅mode w (m+1),mode w (n+1)⁆ =
    ((m:ℂ)-n) • mode w (m+n+1) +
    (if m+n=0 then (((m:ℂ)^3-m)/12*c) • (1 : End ℂ A) else 0)
  grade : ℤ → Submodule ℂ A
  internal : DirectSum.IsInternal grade
  finite : ∀ d, FiniteDimensional ℂ (grade d)
  lowest : grade 0 = ℂ ∙ vac
  positive : ∀ d, d < 0 → grade d = ⊥
  weight : ∀ d x, x ∈ grade d ↔ mode w 1 x = (d:ℂ) • x
  two : w 0 vac ∈ grade 2

namespace System
variable (H : System S vac T) (C : Stress S vac T)

theorem stress : H.Y (C.w 0 vac) = C.w := H.given (H.seeds _ C.supplied)

theorem dilation (u) (p : ℤ) :
    mode C.w 1 * H.Y u p - H.Y u p * mode C.w 1 =
      H.Y (mode C.w 1 u) p + (p:ℂ) • H.Y u p := by
  have e := congrFun (H.singular (C.w 0 vac) u 1) p
  rw [H.stress C,cCoeff,mulBySubPow_one,mulBySub_apply,bracketDist_apply,bracketDist_apply] at e
  have t := (H.mem u).cov (p-1)
  rw [sub_add_cancel,← Int.cast_smul_eq_zsmul ℂ] at t
  change H.Y (mode C.w 1 u) p = mode C.w 1 * H.Y u p - H.Y u p * mode C.w 1 -
    (mode C.w 0 * H.Y u (p-1) - H.Y u (p-1) * mode C.w 0) at e
  rw [C.translation,t] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

theorem grade_mode {d e : ℤ} (u : A) (hu : u ∈ C.grade d) (v : A) (hv : v ∈ C.grade e)
    (n : ℤ) : mode (H.Y u) n v ∈ C.grade (d+e-n-1) := by
  rw [C.weight]
  change mode C.w 1 (H.Y u (-n-1) v) = ((d+e-n-1:ℤ):ℂ) • H.Y u (-n-1) v
  have k := DFunLike.congr_fun (H.dilation C u (-n-1)) v
  rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,(C.weight _ _).mp hv,map_smul,
    (C.weight _ _).mp hu,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at k
  change _ - _ = (d:ℂ) • H.Y u (-n-1) v + _ at k
  push_cast at k ⊢
  rw [sub_eq_iff_eq_add.mp k]
  module

def build : VertexOperatorAlgebra A where
  grading := C.grade
  isInternal := C.internal
  finrank := C.finite
  Y := H.Y
  vacuum := vac
  vacuum_mem := by rw [C.lowest];exact Submodule.mem_span_singleton_self _
  grading_mode := H.grade_mode C
  vacuum_Y := by
    obtain ⟨a,m,e,f⟩ := C.unit
    exact (congrArg H.Y e.symm).trans ((H.given (H.seeds a m)).trans f)
  creation := fun u => ⟨H.base u,fun n h => (H.mem u).create (-n-1) (by omega)⟩
  locality := fun u v => Family.mutually H.pairs (H.mem u) (H.mem v)
  regularity := by
    intro u v
    obtain ⟨p,k⟩ := (H.mem u).field v
    exact ⟨-p,fun n h => k _ (by omega : -n-1 < p)⟩
  conformalVector := C.w 0 vac
  conformal_mem := C.two
  centralCharge := C.c
  virasoro := by rw [H.stress C];exact C.vir
  L0_grading := by rw [H.stress C];exact fun x m => (C.weight _ _).mp m
  translation := by rw [H.stress C,C.translation];exact H.translate
  vacuum_grade := C.lowest
  positivity := C.positive

#print axioms build
end System
end MonsterRoute.Seeds
