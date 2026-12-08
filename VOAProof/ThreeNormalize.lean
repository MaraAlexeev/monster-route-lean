import ThreeLabels
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Group.Continuity

/-! Two observations on the imaginary axis identify the label map.
The horizontal sum detects quietness. A phase-free row has maximal
absolute value on its row. The vacuum makes only horizontal labels
survive at infinity. -/
noncomputable section
namespace MonsterRoute.Three
open Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

def excess (F : Plane p → ℂ) := ∑ b, (F (0,0) - F (0,b))

theorem axis_sum {g : Plane p ≃+ Plane p} (c : (g (0,1)).1 = 0)
    (F : Plane p → ℂ) : excess (F ∘ g) = excess F := by
  let d := (g (0,1)).2
  have e (b : ZMod p) : g (0,b) = (0,b*d) := by
    rw [coordinates]
    simp [c,d]
  have inj : Function.Injective (fun b => b*d) := by
    intro i j eq
    have h : g (0,i) = g (0,j) := by
      dsimp only at eq
      rw [e,e,eq]
    exact congrArg Prod.snd (g.injective h)
  let s := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  unfold excess
  simp only [Function.comp_apply,e,zero_mul]
  exact s.sum_comp (fun b => F (0,0) - F (0,b))

theorem from_axis {g : Plane p ≃+ Plane p} (law : Relations g)
    (change : ∃ F : Plane p → ℂ, excess (F ∘ g) ≠ excess F)
    (Y : ℕ → Plane p → ℝ)
    (lim : ∀ x, Tendsto (fun n => Y n x) atTop (𝓝 (if x.1 = 0 then 1 else 0)))
    (maximal : ∀ n b, Y n (g (1,b)) ≤ Y n (g (1,0))) :
    ∀ x, g x = flip x := by
  have c : (g (0,1)).1 ≠ 0 := by
    obtain ⟨F,ne⟩ := change
    exact fun eq => ne (axis_sum eq F)
  apply determine law c
  by_contra a
  let b := -(g (1,0)).1 / (g (0,1)).1
  have e : (g (1,b)).1 = 0 := by
    rw [coordinates]
    simp [b,c]
  have bad := le_of_tendsto_of_tendsto' (lim (g (1,b))) (lim (g (1,0)))
    (fun n => maximal n b)
  rw [ite_eq_left e,ite_eq_right a] at bad
  exact not_le_of_gt one_pos bad

#print axioms from_axis
end MonsterRoute.Three
