import GridAssociator

/-! The two hexagons make the remaining discrepancy biadditive.
Three diagonal values suffice to eliminate it on a rank-two grid. -/
namespace MonsterRoute.Gluing
variable {H : Type*} [AddCommGroup H]

structure Braiding (H : Type*) [AddCommGroup H] extends Associator H where
  O : Grid → Grid → H
  right : ∀ x y z, O x (y+z) = O x y + O x z + F y x z - F x y z - F y z x
  left : ∀ x y z, O (x+y) z = O x z + O y z + F x y z + F z x y - F x z y

private theorem vanish (p : Grid → H) (add : ∀ x y, p (x+y) = p x + p y)
    (a : p u = 0) (b : p v = 0) (x : Grid) : p x = 0 := by
  have z := add 0 0
  rw [zero_add] at z
  have t : p 0 = 0 := by linear_combination (norm := abel) -z
  exact (grid_const p (fun y => by rw [add,a,add_zero]) (fun y => by rw [add,b,add_zero]) x).trans t

theorem Braiding.normalize (P : Braiding H)
    (a : P.O u u = 0) (b : P.O v v = 0) (d : P.O (u+v) (u+v) = 0) :
    ∃ c : Grid → Grid → H, (∀ x, c 0 x = 0) ∧ (∀ x, c x 0 = 0) ∧
      P.splits c ∧ ∀ x y, c x y - c y x = P.O x y := by
  obtain ⟨c,zero,unit,s,r⟩ := P.toAssociator.normalize (P.O u v)
  let D := fun x y => P.O x y - c x y + c y x
  have right (x y z) : D x (y+z) = D x y + D x z := by
    dsimp only [D]
    have t := s y x z
    rw [add_comm y x] at t
    have w := s y z x
    rw [add_comm z x] at w
    linear_combination (norm := abel) P.right x y z + s x y z - t + w
  have left (x y z) : D (x+y) z = D x z + D y z := by
    dsimp only [D]
    have t := s x z y
    rw [add_comm z y] at t
    have w := s z x y
    rw [add_comm z x] at w
    linear_combination (norm := abel) P.left x y z - s x y z + t - w
  have uu : D u u = 0 := by simp [D,a]
  have vv : D v v = 0 := by simp [D,b]
  have uv : D u v = 0 := by dsimp only [D]; linear_combination (norm := abel) -r
  have vu : D v u = 0 := by
    have t : D (u+v) (u+v) = 0 := by simp [D,d]
    simpa only [left,right,uu,uv,vv,zero_add,add_zero] using t
  refine ⟨c,zero,unit,s,fun x y => ?_⟩
  have t := vanish (fun i => D i y) (fun i j => left i j y)
    (vanish (D u) (right u) uu uv y) (vanish (D v) (right v) vu vv y) x
  dsimp only [D] at t
  linear_combination (norm := abel) -t

#print axioms Braiding.normalize
end MonsterRoute.Gluing
