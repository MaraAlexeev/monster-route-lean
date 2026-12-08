import TwistDenominator
import CoprimeLift

/-! Restrict a non-generator sector of an actual cyclic move to the smaller
denominator of its twist. Only the inclusion into the integral weights is
used. We never assume that a non-generator sector contains all of them. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA Products Fractional
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Obj} {t h : Aut X.V} {z : Aut Y.V} {N m d i : ℕ} {a : ℂ}
  {e : ExtendsFixed t Y.V}

theorem power_sector (pm : 0 < m) (pd : 0 < d) (eq : N = d*m)
    (per : h^m = 1) (power_eq : t^i = h) (sec : Sector N i e z a) :
    ∃ (s : Sample h m) (p : Y.A →ₗ[ℂ] s.carrier),
      (∀ y, p y ∈ integral s.twist) ∧
      (∀ (u : (orbifold (Subgroup.zpowers t)).carrier) k y, p (Y.V.smul (e.f u) k y) = s.twist.YM u.val ((m:ℤ)*k) (p y)) ∧
      ∃ y ∈ part z a, p y ≠ 0 := by
  subst h
  obtain ⟨M,ad,mo,T,p,ir,⟨k,_,live,all⟩,act,_,_,occ,into,_⟩ := sec
  have low : Bottom T ((k:ℂ)/N) := by
    intro v hv
    obtain ⟨r,rfl⟩ := all v hv
    rw [Complex.add_re,show (r:ℂ)/N = ((r:ℝ)/N : ℝ) by push_cast; rfl,Complex.ofReal_re]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  let s : Sample (t^i) m := {
    carrier := M, twist := shrink T pm pd eq, simple := shrink_simple T pm pd eq per ir,
    w := _, low := low, x := x, mem := hx, ne := nz }
  obtain ⟨y,hy,ny⟩ := occ
  refine ⟨s,p,fun v => into (LinearMap.mem_range_self p v),?_,y,mem.mpr hy,ny⟩
  intro u l v
  rw [act]
  change T.YM _ _ _ = T.YM _ ((d:ℤ)*(m*l)) _
  rw [← mul_assoc,← Nat.cast_mul,← eq]

#print axioms power_sector
end MonsterRoute.Canonical
