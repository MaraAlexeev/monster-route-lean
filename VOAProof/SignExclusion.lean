import SignOperator
import TraceShell
import OrbitRoute

/-! A direct exclusion on the Moonshine side. The defining sign
involution necessarily restores currents. No reverse orbifold theorem
or classification of twisted modules is used. -/
noncomputable section
namespace MonsterRoute.Involutions
open VOA VOA.VertexOperatorAlgebra VOA.Moonshine AutMonster MonsterAction MonsterGriess GriessDictionary
open Canonical Canonical.ZhuTest Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
local notation "V" => VnatVOA
local notation "B" => MoonTwo
local notation "Q" => SimpleNat.natForm

open Fractional

theorem sign_cubic (s : Sample moonSign 2) :
    (s.w-1) * (124*s.w^2 - 310*s.w + 192) = 0 := by
  obtain ⟨D,h,t,p⟩ := operator_exists s
  have e := trace_six D (value s) h p
  rw [energy_cubic s sign_square,t] at e
  linear_combination e

theorem sign_bottom (s : Sample moonSign 2) (a : ℕ) (e : s.w = (a:ℂ)/2) : s.w = 1 := by
  have nz : 124*s.w^2 - 310*s.w + 192 ≠ 0 := by
    rw [e,show (124:ℂ)*((a:ℂ)/2)^2 - 310*((a:ℂ)/2) + 192 =
      31*((a:ℂ)-2)*(a-3)+6 by ring]
    have pos : (0:ℤ) < 31*((a:ℤ)-2)*(a-3)+6 := by
      have t : (a:ℤ) ≤ 2 ∨ 3 ≤ (a:ℤ) := by omega
      rcases t with h|h
      · nlinarith [mul_nonneg (show 0 ≤ 2-(a:ℤ) by omega) (show 0 ≤ 3-(a:ℤ) by omega)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 2 ≤ (a:ℤ) by omega)) (sub_nonneg.mpr h)]
    exact_mod_cast pos.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sign_cubic s)).resolve_right nz)

theorem sign_restores {Y : Obj} {e : ExtendsFixed moonSign Y.V} (cy : Cyclic 2 e) : ¬ Y.quiet := by
  obtain ⟨M,ad,mo,T,⟨ir,a,_,occ,all⟩,z,b,⟨D⟩⟩ := first_present (Y := Y) cy
  have low : Bottom T ((a:ℂ)/2) := by
    intro v hv
    obtain ⟨k,rfl⟩ := all v hv
    norm_num
    positivity
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot occ
  norm_num at hx
  let s : Sample moonSign 2 :=
    {carrier := M, twist := T, simple := ir, w := _, low := low, x := x, mem := hx, ne := nz}
  have eq : (a:ℂ)/2 = 1 := sign_bottom s a rfl
  rw [eq] at hx
  obtain ⟨y,_,hy,ey⟩ := lift_level T (Y := Y) D (d := 1) (x := x) (by simpa using hx)
  intro q
  rw [show Y.V.grading 1 = ⊥ from q,Submodule.mem_bot] at hy
  exact nz (ey.symm.trans (by rw [hy,map_zero]))

#print axioms sign_cubic
#print axioms sign_bottom
#print axioms sign_restores
#check sign_restores
end MonsterRoute.Involutions
