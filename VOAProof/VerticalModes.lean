import ReadDegree
import VerticalSeries

/-! Möbius covariance in mode notation, including the lowest degree. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


variable (pos : 0 < n) (per : g^n = 1)
    (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (pass : Passage s r P z b) {y : B} {x : s.carrier} (hy : y ∈ part z b⁻¹) (hx : r x = a • x)
    {m : ℤ} {h : ℂ} {k : ℤ} (my : y ∈ W.grading m) (wx : x ∈ s.twist.weight h)
    (base : (k:ℂ)/n = h-m-1) {D : ℕ} (pd : 0 < D)
    (inv : F.IsFullyInvariant) (rad : F.leftRadical = ⊥)
local notation "Y" => vertical W s pos per (tensorAt data na ra)
local notation "Z" => modes W s D Y
include pos per pass hy hx my wx base pd

theorem mode_dy (p : ℤ) (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥) :
    Z p (W.L (-1) y) x = -((p:ℂ)/D) • Z (p-D) y x := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have nd : (D:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  have w : W.L (-1) y ∈ W.grading (m+1) := by simpa using ordinary my (-1)
  have e : ((k-n:ℤ):ℂ)/n = h-((m+1:ℤ):ℂ)-1 := by
    push_cast; rw [sub_div,base,div_self nn]; ring
  rw [read_mode pos pd Y w wx e,read_mode pos pd Y my wx base,
    read_derivative _ _ _ _ (vertical_dy pos per data na ra pass hy hx my wx base iv rd)]
  push_cast
  rw [sub_div,div_self nd,show (m:ℂ)+1+h-p/D-1 = m+h-(p/D-1)-1 by ring]
  congr 1
  ring

theorem mode_dx (p : ℤ) (iv : F.IsFullyInvariant) (rd : F.leftRadical = ⊥) :
    Z p y (raise s x) = V.L (-1) (Z p y x) + ((p:ℂ)/D) • Z (p-D) y x := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have nd : (D:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  have e : ((k+n:ℤ):ℂ)/n = (h+1)-m-1 := by
    push_cast; rw [add_div,base,div_self nn]; ring
  rw [read_mode pos pd Y my (raised pos per wx) e,read_mode pos pd Y my wx base,
    read_mode pos pd Y my wx base,read_translation _ _ _ _ _
      (vertical_dx pos per data na ra pass hy hx my wx base iv rd)]
  push_cast
  rw [sub_div,div_self nd,show (m:ℂ)+(h+1)-p/D-1-1 = m+h-p/D-1 by ring,
    show (m:ℂ)+(h+1)-p/D-1 = m+h-(p/D-1)-1 by ring]
  module

theorem mode_lower (p : ℤ) :
    V.L 1 (Z p y x) = (2*(m:ℂ)-p/D-2) • Z (p+D) y x +
      Z p (W.L 1 y) x + Z p y (lower s x) := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have nd : (D:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
  have w : lower s x ∈ s.twist.weight (h-1) := by simpa using lower_grade pos per wx 1
  have ey : ((k+n:ℤ):ℂ)/n = h-((m-1:ℤ):ℂ)-1 := by
    push_cast; rw [add_div,base,div_self nn]; ring
  have ex : ((k-n:ℤ):ℂ)/n = (h-1)-m-1 := by
    push_cast; rw [sub_div,base,div_self nn]; ring
  have zero : V.L 1 (Y m h k 0 y x) = 0 := by
    have u := ordinary (vertical_grade pos per data na ra pass hy hx my wx base 0).1 1
    rwa [V.positivity _ (by norm_num),Submodule.mem_bot] at u
  have e := read_lower (fun d => Y m h k d y x)
    (fun d => Y (m-1) h (k+n) d (W.L 1 y) x)
    (fun d => Y m (h-1) (k-n) d y (lower s x)) (V.L 1) m h zero (vertical_lower pos per data na ra pass hy hx my wx base)
    ((m:ℂ)+h-(p:ℂ)/D-2)
  rw [read_mode pos pd Y my wx base,read_mode pos pd Y my wx base,
    read_mode pos pd Y (ordinary my 1) wx ey,read_mode pos pd Y my w ex]
  push_cast
  rw [add_div,div_self nd,show (m:ℂ)+h-(p/D+1)-1 = m+h-p/D-2 by ring,
    show (m:ℂ)-1+h-p/D-1 = m+h-p/D-2 by ring,
    show (m:ℂ)+(h-1)-p/D-1 = m+h-p/D-2 by ring]
  rwa [show (m:ℂ)+h-p/D-2+1 = m+h-p/D-1 by ring,
    show (m:ℂ)-h+(m+h-p/D-2) = 2*m-p/D-2 by ring] at e

#print axioms mode_dy
#print axioms mode_dx
#print axioms mode_lower
end MonsterRoute.PowerSectors.Desc
end
