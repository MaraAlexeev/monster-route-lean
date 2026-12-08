import BottomReadings
import TwistRelation
import SixthRelation

/-! Normalize a lowest-space matrix coefficient and extend the
energy-preserving readings linearly across source weights. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra Module Fractional Canonical.ZhuTest
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} (s : Sample g 2)
local notation "Y" => s.twist.YM
local notation "w" => V.conformalVector

def partRead (d : ℤ) : A →ₗ[ℂ] ℂ where
  toFun u := s.read (Y u (2*d-2) s.x)
  map_add' := by intros; simp
  map_smul' := by intros; simp

open Classical in
def value : A →ₗ[ℂ] ℂ :=
  (DirectSum.toModule ℂ ℤ ℂ (fun d => (partRead s d).comp (V.grading d).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V.grading) V.isInternal).symm.toLinearMap

local notation "F" => value s

theorem eval {d x} (hx : x ∈ V.grading d) : F x = s.read (Y x (2*d-2) s.x) := by
  classical
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap V.grading) V.isInternal
  let y := DirectSum.lof ℂ ℤ (fun j => ↥(V.grading j)) d ⟨x,hx⟩
  have eq : b y = x := DirectSum.coeLinearMap_lof _ _ _
  change DirectSum.toModule ℂ ℤ ℂ (fun j => (partRead s j).comp (V.grading j).subtype) (b.symm x) = _
  rw [← eq,b.symm_apply_apply,eq]
  unfold y
  rw [DirectSum.toModule_lof]
  rfl

theorem read_vac : F V.vacuum = 1 := by
  rw [eval s V.vacuum_mem,s.twist.vacuum_YM]
  norm_num [s.read_self]

theorem read_energy : F w = s.w := by
  rw [eval s V.conformal_mem,show (2:ℤ)*2-2 = (↑(2:ℕ) : ℤ) by decide,
    s.twist.L0_weight _ _ s.mem,map_smul,s.read_self,smul_eq_mul,mul_one]

theorem shift (sq : g^2 = 1) {d x} (hx : x ∈ V.grading d) :
    F (V.L (-1) x) = -(d:ℂ) * F x := by
  rw [eval s (V.L_neg_one_raise hx),eval s hx]
  rw [← T_eq_Lneg1]
  rw [Twist.translate_all s.twist sq,map_smul,smul_eq_mul]
  rw [show 2*(d+1)-2 = 2*d by ring]
  push_cast
  ring

theorem vanish {x y} (hx : x ∈ V.grading 2) (hy : y ∈ V.grading 2)
    (k : ℤ) (big : 4 ≤ k) : V.smul x k y = 0 := by
  have h := V.smul_mem_grading hx hy k
  rwa [V.positivity _ (by omega),Submodule.mem_bot] at h

theorem odd_series (sq : g^2 = 1) {x y} (hx : x ∈ V.grading 2) (hy : y ∈ V.grading 2)
    (odd : g x = -x) (l : ℤ) (neg : l < 0) (D : ℕ) (cut : 4 ≤ l+D) :
    ∑ i ∈ Finset.range D, cbinom (3/2) i * F (V.smul x (l+i) y) = 0 := by
  have t := Twist.relation s.twist sq s.low 2 2 x y hx hy odd l neg D
    (fun i h => vanish hx hy _ (by omega))
  have a := congrArg (fun f : End ℂ (s.twist.weight s.w) => s.functional (f s.vector)) t
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_zero,map_sum,map_smul,
    smul_eq_mul] at a
  refine Eq.trans (Finset.sum_congr rfl ?_) a
  intro i _
  rw [eval s (V.smul_mem_grading hx hy _)]
  norm_num
  left
  rw [show 4-l-1-(i:ℤ) = 4-(l+i)-1 by ring]
  rfl

#print axioms odd_series
end MonsterRoute.Involutions
