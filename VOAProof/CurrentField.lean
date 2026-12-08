import OneCurrent
import SeedVOA

/-! An ordinary primary current of weight one is determined by a
single operator R, its mode 1. The formula below turns this operator
back into a field. Translation and truncation follow from primarity. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {T : End ℂ A}
    {vac : A} {U : Set (FormalDist (End ℂ A))}

namespace Stress
variable (C : Stress U vac T) (R : End ℂ A)

def L (m : ℤ) := mode C.w (m+1)
def J (m : ℤ) := -⁅mode C.w m,R⁆
def moving : FormalDist (End ℂ A) := fun p => C.J R (-p-1)

theorem recover {K : ℤ → End ℂ A} (primary : ∀ k p, ⁅C.L k,K p⁆ = -(p:ℂ) • K (k+p))
    (m : ℤ) : C.J (K 1) m = K m := by
  have t := primary (m-1) 1
  rw [L,sub_add_cancel] at t
  rw [J,t];simp

theorem mode_moving (m : ℤ) : mode (C.moving R) m = C.J R m := by
  rw [mode_apply,moving,show -(-m-1)-1 = m by ring]

variable (H : Current C.L (C.J R))
include H

theorem cov : Reconstruction.DCovariant T (C.moving R) := by
  intro p
  have e := H.primary (-1) (-p-1)
  rw [L,neg_add_cancel,C.translation,show -1+(-p-1) = -(p+1)-1 by ring] at e
  change ⁅T,C.J R (-p-1)⁆ = (p+1) • C.J R (-(p+1)-1)
  rw [e,← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  module

theorem lower (m d : ℤ) (x) (h : x ∈ C.grade d) : C.J R m x ∈ C.grade (d-m) := by
  have e := DFunLike.congr_fun (H.primary 0 m) x
  rw [L,zero_add,zero_add,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,End.mul_apply,
    End.mul_apply,(C.weight _ _).mp h,map_smul,LinearMap.smul_apply] at e
  rw [C.weight,Int.cast_sub,sub_eq_iff_eq_add.mp e]
  module

theorem trunc : IsField (C.moving R) := by
  intro x
  have m : x ∈ ⨆ i, C.grade i := by rw [C.internal.submodule_iSup_eq_top];trivial
  refine Submodule.iSup_induction C.grade (motive := fun x => ∃ B : ℤ, ∀ k < B, C.moving R k x = 0)
    m ?_ ?_ ?_
  · intro d y h
    refine ⟨-d-1,fun k l => ?_⟩
    have z := C.lower R H (-k-1) d y h
    rw [C.positive _ (by omega),Submodule.mem_bot] at z
    exact z
  · exact ⟨0,fun _ _ => map_zero _⟩
  · rintro x y ⟨a,h⟩ ⟨b,t⟩
    exact ⟨min a b,fun k l => by rw [map_add,h k (by omega),t k (by omega),add_zero]⟩

theorem create (zero : C.J R 0 vac = 0) (q : ℤ) (neg : q < 0) : C.moving R q vac = 0 := by
  change C.J R (-q-1) vac = 0
  by_cases e : -q-1 = 0
  · rw [e,zero]
  have t := C.lower R H (-q-1) 0 vac (by rw [C.lowest];exact Submodule.mem_span_singleton_self _)
  rwa [C.positive _ (by omega),Submodule.mem_bot] at t

#print axioms recover
#print axioms trunc
end Stress
end MonsterRoute.Seeds
