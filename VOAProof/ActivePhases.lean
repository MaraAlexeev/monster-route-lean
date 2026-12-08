import LineTurn
import LiftBottom

/-! Suppose positive states in just the neutral block vanish in Zhu's
algebra. Acting on a bottom vector by a positive zero mode then
strictly decreases the number of phases that can still act. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum Fractional.Column
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {A M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup G] [Fintype G] {V : VertexOperatorAlgebra A}
    (T : WeakModule V M) (P : Blocks G A)

structure Neutral (V : VertexOperatorAlgebra A) (P : Blocks G A) : Prop where
  project : ∀ i d x, x ∈ V.grading d → P.p i x ∈ V.grading d
  stress : P.In 0 V.conformalVector
  product : ∀ {i j x y}, P.In i x → P.In j y → ∀ m, P.In (i+j) (V.smul x m y)
  van : ∀ d : ℤ, 0 < d → ∀ x ∈ V.grading d, P.In 0 x → x ∈ O V

def actsAt (x : M) (i : G) : Prop :=
  ∃ (d : ℤ) (u : A), 0 < d ∧ u ∈ V.grading d ∧ P.In i u ∧ oLevW T 0 u x ≠ 0

def active (x : M) : Finset G := by
  classical
  exact Finset.univ.filter (actsAt T P x)

theorem active_mem {x i} : i ∈ active T P x ↔ actsAt T P x i := by
  classical
  simp [active]

theorem bottom_stable {x : M} (hx : x ∈ Omega T) {d : ℤ} {u : A} (hu : u ∈ V.grading d) :
    oLevW T 0 u x ∈ Omega T := by
  rw [oLevW_homogeneous T 0 hu,add_zero]
  intro p v hv k hk
  have e := T.jacobi v u x 0 k (d-1)
  rw [finsum_eq_single _ (0:ℤ) (fun i h => by rw [cbz_zero_left,ite_eq_right h,mul_zero,zero_smul]),
    finsum_eq_zero_of_forall_eq_zero] at e
  · simpa only [zero_add,add_zero,sub_zero,cbz_zero,show negOnePow 0 = 1 by simp [negOnePow],
      one_mul,one_smul,hx p v hv k hk,map_zero] using e
  · intro i
    rw [zero_add,hx _ _ (V.smul_mem_grading hv hu i) (k+(d-1)-i) (by omega),smul_zero]

variable {P}
namespace Neutral
variable (N : Neutral V P)
include N

theorem stress_in : V.conformalVector ∈ O V :=
  N.van 2 (by decide) _ V.conformal_mem N.stress

theorem inactive {x} (hx : x ∈ Omega T) : 0 ∉ active T P x := by
  intro h
  obtain ⟨d,u,p,m,t,z⟩ := (active_mem _ _).mp h
  exact z (O_annihilates_Omega T (N.van d p u m t) hx)

theorem translate {x} (hx : x ∈ Omega T) {d : ℤ} {u : A} {i : G} (p : 0 < d)
    (m : u ∈ V.grading d) (t : P.In i u) {j : G}
    (h : j ∈ active T P (oLevW T 0 u x)) : j+i ∈ active T P x := by
  obtain ⟨e,v,q,l,r,nz⟩ := (active_mem _ _).mp h
  rw [← oOmega_zhuMul_mult T _ _ hx,zhuMul_homogeneous V l] at nz
  by_contra no
  apply nz
  rw [map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have := Finset.mem_range.mp hk
  have z : oLevW T 0 (V.smul v ((k:ℤ)-1) u) x = 0 := by
    by_contra bad
    exact no ((active_mem _ _).mpr ⟨_,_,by omega,V.smul_mem_grading l m _,N.product r t _,bad⟩)
  rw [map_smul,LinearMap.smul_apply,z,smul_zero]

theorem decreases {x} (hx : x ∈ Omega T) {d : ℤ} {u : A} {i : G} (p : 0 < d)
    (m : u ∈ V.grading d) (t : P.In i u) (nz : oLevW T 0 u x ≠ 0) :
    (active T P (oLevW T 0 u x)).card < (active T P x).card := by
  classical
  let f := fun j : G => j+i
  have inj : Function.Injective f := fun _ _ e => add_right_cancel e
  rw [← Finset.card_image_of_injective _ inj]
  apply Finset.card_lt_card
  refine ⟨?_,fun le => ?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact N.translate T hx p m t hj
  have h : i ∈ active T P x := (active_mem _ _).mpr ⟨d,u,p,m,t,nz⟩
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (le h)
  have z : j = 0 := inj (e.trans (zero_add i).symm)
  exact N.inactive T (bottom_stable T hx m) (z ▸ hj)

end Neutral
#print axioms Neutral.decreases
end MonsterRoute.Canonical.ZhuTest
