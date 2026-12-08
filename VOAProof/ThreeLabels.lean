import SplitFourier
import Mathlib.Tactic.LinearCombination

/-! Determine the label permutation from two modular relations and
the two entries detected by the untwisted characters and vacuum. -/
noncomputable section
namespace MonsterRoute.Three
variable {p : ℕ} [hp : Fact p.Prime]
abbrev Plane (p : ℕ) := ZMod p × ZMod p

def shear (x : Plane p) : Plane p := (x.1, x.2+x.1)
def flip (x : Plane p) : Plane p := (x.2, -x.1)

theorem coordinates (g : Plane p ≃+ Plane p) (x : Plane p) :
    g x = (x.1 * (g (1,0)).1 + x.2 * (g (0,1)).1,
           x.1 * (g (1,0)).2 + x.2 * (g (0,1)).2) := by
  have h : x.1.val • ((1,0) : Plane p) + x.2.val • ((0,1) : Plane p) = x := by
    ext <;> simp [nsmul_eq_mul]
  have e := congrArg g h
  rw [map_add, map_nsmul, map_nsmul] at e
  exact e.symm.trans (by ext <;> simp [nsmul_eq_mul])

structure Relations (g : Plane p ≃+ Plane p) : Prop where
  commute : ∀ x, g (g (shear x)) = shear (g (g x))
  cube : ∀ x, shear (g (shear (g (shear (g x))))) = g (g x)

theorem determine {g : Plane p ≃+ Plane p} (law : Relations g)
    (c : (g (0,1)).1 ≠ 0) (a : (g (1,0)).1 = 0) : ∀ x, g x = flip x := by
  have d : (g (0,1)).2 = 0 := by
    have e := congrArg Prod.fst (law.commute (1,0))
    rw [coordinates g (g (shear (1,0))), coordinates g (shear (1,0))] at e
    change _ = (g (g (1,0))).1 at e
    rw [coordinates g (g (1,0))] at e
    simp only [shear,a,mul_zero,zero_add,one_mul] at e
    apply mul_right_cancel₀ c
    rw [zero_mul]
    linear_combination e
  have b : (g (1,0)).2 ≠ 0 := by
    intro z
    have e : g (1,0) = g 0 := by rw [map_zero]; exact Prod.ext a z
    have := g.injective e
    simp at this
  have lin (x) : g x = (x.2 * (g (0,1)).1, x.1 * (g (1,0)).2) := by
    simpa [a,d] using coordinates g x
  have e := law.cube (1,0)
  rw [lin (shear (g (shear (g (1,0))))), lin (shear (g (1,0))), lin (g (1,0))] at e
  simp only [shear,a,zero_mul,add_zero,zero_add,Prod.mk.injEq] at e
  have u := mul_ne_zero b c
  have one : (g (0,1)).1 = 1 := mul_left_cancel₀ u (e.1.trans (mul_one _).symm)
  have m := e.2
  rw [← mul_add, mul_eq_zero] at m
  have neg := m.resolve_left u
  rw [one] at neg
  intro x
  rw [lin, one, eq_neg_of_add_eq_zero_left neg]
  simp [flip]

#print axioms coordinates
#print axioms determine
end MonsterRoute.Three
