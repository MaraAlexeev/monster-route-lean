import EvenReading
import OddReading

/-! Evaluate the universal weight-six descendant on an involution twist.
The calculation only uses the fixed conformal vector in first position. -/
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

local notation "F" => value s
local notation "t" => V.L (-1)
local notation "u" => V.L (-2)
local notation "r" => V.L (-3)
local notation "p" => V.L (-4)

theorem raise_two (sq : g^2 = 1) {d x} (hx : x ∈ V.grading d) :
    F (u x) = (s.w + d) * F x := by
  have h := even_series s sq V.conformal_mem hx g.map_omega (-1) (by decide)
  rw [show 2*d-2* -1-4 = 2*d-2 by ring] at h
  have a := Twist.shifts s.twist sq hx s.mem (2*d-2)
  rw [show s.w + (d:ℂ) - ((2*d-2:ℤ):ℂ)/2 - 1 = s.w by push_cast; ring] at a
  change F (u x) + 2 * F (t x) + F (V.L 0 x) = s.read (Y w 2 (Y x (2*d-2) s.x)) at h
  rw [show Y w 2 _ = _ from s.twist.L0_weight _ _ a,shift s sq hx,V.L_zero_grading _ hx,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,← eval s hx] at h
  linear_combination h

theorem raise_three (sq : g^2 = 1) {d x} (hx : x ∈ V.grading d) :
    F (r x) = -(2*s.w + d) * F x := by
  have h := even_series s sq V.conformal_mem hx g.map_omega (-2) (by decide)
  rw [Twist.above s.twist sq hx s.low s.mem _ (by omega),map_zero,map_zero] at h
  change F (r x) + 2 * F (u x) + F (t x) = 0 at h
  rw [raise_two s sq hx,shift s sq hx] at h
  linear_combination h

theorem energy_cubic (sq : g^2 = 1) :
    F (sixthVector V) = s.w * (124*s.w^2 - 434*s.w + 374) := by
  have a := V.conformal_mem
  have b : t w ∈ V.grading 3 := V.L_neg_one_raise a
  have c : t (t w) ∈ V.grading 4 := V.L_neg_one_raise b
  have e : t (t (t w)) ∈ V.grading 5 := V.L_neg_one_raise c
  have f : u w ∈ V.grading 4 := by
    have z := V.smul_mem_grading a a (-1)
    norm_num at z
    exact z
  have h := even_pole s sq a a g.map_omega
  change F (p w + (2:ℂ) • r w + u w) = 0 at h
  rw [map_add,map_add,map_smul,smul_eq_mul,raise_three s sq a,raise_two s sq a,read_energy] at h
  simp only [sixthVector,map_add,map_smul,smul_eq_mul,shift s sq e,shift s sq c,
    raise_three s sq b,raise_three s sq a,shift s sq b,shift s sq a,raise_two s sq f,
    raise_two s sq a,read_energy]
  push_cast at h ⊢
  linear_combination (15623/12) * h

#print axioms energy_cubic
end MonsterRoute.Involutions
