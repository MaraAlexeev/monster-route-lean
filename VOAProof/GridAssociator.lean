import GridPrimitive

/-! Normalize an associator on two integer charges. The free choice of
the difference across the first square will also fix the braiding. -/
namespace MonsterRoute.Gluing
variable {H : Type*} [AddCommGroup H]

structure Associator (H : Type*) [AddCommGroup H] where
  F : Grid → Grid → Grid → H
  first : ∀ x y, F 0 x y = 0
  middle : ∀ x y, F x 0 y = 0
  last : ∀ x y, F x y 0 = 0
  pent : ∀ x y z t, F x y z + F x (y+z) t + F y z t = F (x+y) z t + F x y (z+t)

namespace Associator
variable (P : Associator H)
def splits (c : Grid → Grid → H) : Prop :=
  ∀ x y z, c x y + c (x+y) z = P.F x y z + c y z + c x (y+z)

private theorem extend (c : Grid → Grid → H) (zero : ∀ x, c x 0 = 0)
    (step : ∀ t, t = u ∨ t = v → ∀ x y,
      c x (y+t) = c x y + c (x+y) t - c y t - P.F x y t) : P.splits c := by
  intro x y z
  let d := fun w => c x y + c (x+y) w - P.F x y w - c y w - c x (y+w)
  have same (t) (ht : t = u ∨ t = v) (w) : d (w+t) = d w := by
    dsimp only [d]
    rw [step t ht (x+y),step t ht y,← add_assoc y w t,step t ht x (y+w),
      add_assoc x y w]
    linear_combination (norm := abel) P.pent x y w t
  have a := grid_const d (same u (.inl rfl)) (same v (.inr rfl)) z
  have b : d 0 = 0 := by simp [d,P.last,zero]
  dsimp only [d] at a b
  linear_combination (norm := abel) a + b

theorem normalize (r : H) :
    ∃ c : Grid → Grid → H, (∀ x, c 0 x = 0) ∧ (∀ x, c x 0 = 0) ∧
      P.splits c ∧ c u v - c v u = r := by
  let B := fun z => r + P.F z u v - P.F z v u
  choose b bz bs using fun j => line (fun i => B (i,j))
  let A := fun z : Grid => b z.2 z.1
  have az : A 0 = 0 := bz 0
  have step (z) : A (z+u) = A z + B z := by
    obtain ⟨i,j⟩ := z
    simpa [A,u] using bs j i
  let f := fun x y => -P.F x y u
  let g := fun x y => A (x+y) - A y - P.F x y v
  have flat (x y) : f x y + g x (y+u) = g x y + f x (y+v) := by
    dsimp only [f,g]
    rw [← add_assoc x y u,step,step]
    dsimp only [B]
    have t := P.pent x y v u
    rw [add_comm v u] at t
    linear_combination (norm := abel) t - P.pent x y u v
  choose c cz cu cv using fun x => primitive (f x) (g x) (flat x)
  have zu (x) : c x u = 0 := by simpa [cz,f,P.middle] using cu x 0
  have zv (x) : c x v = A x := by simpa [cz,g,P.middle,az] using cv x 0
  refine ⟨c,?_,cz,P.extend c cz ?_,?_⟩
  · intro x
    refine (grid_const (c 0) ?_ ?_ x).trans (cz 0)
    · intro y; simp [cu,f,P.first]
    · intro y; simp [cv,g,P.first]
  · rintro t (rfl|rfl) x y
    · simp [cu,zu,f,sub_eq_add_neg]
    · rw [cv,zv,zv]
      dsimp only [g]
      abel
  · rw [zv,zu,sub_zero]
    simpa [az,B,P.first] using step 0

end Associator
#print axioms Associator.normalize
end MonsterRoute.Gluing
