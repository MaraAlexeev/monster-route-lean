import LambertCut

/-! The disk expression for a normalized torsion value. The coefficient
of degree p on a horizontal row is essential because of the vacuum. -/
noncomputable section
namespace MonsterRoute.Torsion
open Finset

def model (p u : ℕ) (s h c t : ℂ) :=
  c + lambert p (if u = 0 then p else u) s t + lambert p (p-u) h t -
    (lambert p p 1 t + lambert p p 1 t)

variable {p u : ℕ} {s h : ℂ}

theorem model_hol (hp : 0 < p) (lt : u < p) (hs : ‖s‖ = 1) (hh : ‖h‖ = 1)
    (c : ℂ) : DifferentiableOn ℂ (model p u s h c) disc := by
  have pu : 0 < (if u = 0 then p else u) := by split <;> omega
  have a := (lambert_order hp pu hs le_rfl).hol
  have b := (lambert_order hp (Nat.sub_pos_of_lt lt) hh le_rfl).hol
  have d := (lambert_order hp hp (norm_one (α := ℂ)) le_rfl).hol
  exact ((differentiableOn_const c).add a |>.add b).sub (d.add d)

theorem model_center (hp : 0 < p) (hs : ‖s‖ = 1) (hh : ‖h‖ = 1) (c : ℂ) :
    Vanish (p+1) (fun t => model p 0 s h c t - (c + (s+h-2)*t^p)) := by
  have e (x : ℂ) (hx : ‖x‖ = 1) :=
    lambert_low (N := p+1) hp hp hx 2 (by omega) (by omega)
  have d := e 1 norm_one
  apply (((e s hs).add (e h hh)).sub (d.add d)).congr
  intro t _
  simp [model, low, sum_range_succ]
  ring

theorem model_moving (hp : 0 < p) (hu : 0 < u) (lt : u < p)
    (hs : ‖s‖ = 1) (hh : ‖h‖ = 1) (c : ℂ) :
    Vanish p (fun t => model p u s h c t - (c + low u p s t + low (p-u) p h t)) := by
  have e {k : ℕ} (hk : 0 < k) {x : ℂ} (hx : ‖x‖ = 1) :=
    lambert_low (N := p) hp hk hx p
      (by simpa using Nat.mul_le_mul_right p (show 1 ≤ k from hk)) (by omega)
  have d := lambert_order hp hp (norm_one (α := ℂ)) le_rfl
  apply (((e hu hs).add (e (Nat.sub_pos_of_lt lt) hh)).sub (d.add d)).congr
  intro t _
  simp only [model, ite_eq_right hu.ne']
  ring

#print axioms model_hol
#print axioms model_center
#print axioms model_moving
end MonsterRoute.Torsion
