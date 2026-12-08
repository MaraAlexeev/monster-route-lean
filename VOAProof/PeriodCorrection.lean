import GridBraiding
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Remove the dependence on representatives. Integrate along the two
periods independently on each coset, then change the scalar assigned
to each lattice point by the resulting potential. -/
namespace MonsterRoute.Gluing
variable {H : Type*} [AddCommGroup H]

variable {G : Type*} [AddCommGroup G]

structure Periods (π : Grid →+ G) where
  onto : Function.Surjective π
  K : Grid →+ Grid
  inj : Function.Injective K
  zero : ∀ x, π (K x) = 0
  exact : ∀ x, π x = 0 → ∃ z, K z = x

namespace Periods
variable {π : Grid →+ G} (L : Periods π)

theorem translate (x y) (h : π x = π y) : ∃ z, y = x + L.K z := by
  obtain ⟨z,hz⟩ := L.exact (y-x) (by rw [map_sub,h,sub_self])
  exact ⟨z,by rw [hz]; abel⟩

theorem integrate (f g : Grid → H)
    (flat : ∀ x, f x + g (x+L.K u) = g x + f (x+L.K v)) :
    ∃ p : Grid → H, p 0 = 0 ∧ (∀ x, p (x+L.K u) = p x + f x) ∧
      (∀ x, p (x+L.K v) = p x + g x) := by
  choose r hr using L.onto
  choose b hb using fun x => L.translate (r (π x)) x (hr _)
  have shift (x z) : b (x+L.K z) = b x + z := by
    apply L.inj
    have t := hb (x+L.K z)
    rw [map_add,L.zero,add_zero] at t
    rw [map_add]
    exact add_left_cancel (a := r (π x)) (by rw [← t,← add_assoc,← hb x])
  let atPoint := fun a z => r a + L.K z
  have flat' (a z) : f (atPoint a z) + g (atPoint a (z+u)) =
      g (atPoint a z) + f (atPoint a (z+v)) := by
    simpa [atPoint,map_add,add_assoc] using flat (atPoint a z)
  choose w _ wu wv using fun a =>
    primitive (fun z => f (atPoint a z)) (fun z => g (atPoint a z)) (flat' a)
  let p := fun x => w (π x) (b x)
  refine ⟨fun x => p x - p 0,sub_self _,fun x => ?_,fun x => ?_⟩
  · dsimp only [p]
    rw [map_add,L.zero,add_zero,shift,wu,show atPoint (π x) (b x) = x from (hb x).symm]
    abel
  · dsimp only [p]
    rw [map_add,L.zero,add_zero,shift,wv,show atPoint (π x) (b x) = x from (hb x).symm]
    abel

omit [AddCommGroup H] in
theorem constant (p : Grid → H) (a : ∀ x, p (x+L.K u) = p x)
    (b : ∀ x, p (x+L.K v) = p x) (x y) (h : π x = π y) : p x = p y := by
  obtain ⟨z,rfl⟩ := L.translate x y h
  have t := grid_const (fun i => p (x+L.K i))
    (fun i => by rw [map_add,← add_assoc,a]) (fun i => by rw [map_add,← add_assoc,b]) z
  simpa using t.symm

end Periods
#print axioms Periods.integrate
end MonsterRoute.Gluing
