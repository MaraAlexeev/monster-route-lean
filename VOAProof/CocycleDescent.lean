import PeriodCorrection

/-! The scalar normalization theorem for a quotient of the charge grid
by two independent periods. The pentagon and both hexagons use additive
notation. No division or choice of roots in the coefficient group is needed. -/
namespace MonsterRoute.Gluing
variable {H : Type*} [AddCommGroup H]

variable {G : Type*} [AddCommGroup G] {π : Grid →+ G}

structure Cocycle (G H : Type*) [AddCommGroup G] [AddCommGroup H] where
  F : G → G → G → H
  O : G → G → H
  first : ∀ x y, F 0 x y = 0
  middle : ∀ x y, F x 0 y = 0
  last : ∀ x y, F x y 0 = 0
  unit : ∀ x, O x 0 = 0
  pent : ∀ x y z t, F x y z + F x (y+z) t + F y z t = F (x+y) z t + F x y (z+t)
  right : ∀ x y z, O x (y+z) = O x y + O x z + F y x z - F x y z - F y z x
  left : ∀ x y z, O (x+y) z = O x z + O y z + F x y z + F z x y - F x z y

namespace Cocycle
variable (P : Cocycle G H)

def pull (π : Grid →+ G) : Braiding H where
  F x y z := P.F (π x) (π y) (π z)
  O x y := P.O (π x) (π y)
  first := by simp [P.first]
  middle := by simp [P.middle]
  last := by simp [P.last]
  pent := by intros; simp only [map_add]; apply P.pent
  right := by intros; simp only [map_add]; apply P.right
  left := by intros; simp only [map_add]; apply P.left

structure Solution (P : Cocycle G H) where
  c : G → G → H
  first : ∀ x, c 0 x = 0
  last : ∀ x, c x 0 = 0
  assoc : ∀ x y z, c x y + c (x+y) z = P.F x y z + c y z + c x (y+z)
  swap : ∀ x y, c x y - c y x = P.O x y

private theorem periodic (L : Periods π) (diag : ∀ x, P.O x x = 0) :
    ∃ d : Grid → Grid → H, (∀ x, d 0 x = 0) ∧ (∀ x, d x 0 = 0) ∧
      (P.pull π).splits d ∧ (∀ x y, d x y - d y x = P.O (π x) (π y)) ∧
      ∀ x y z t, π x = π z → π y = π t → d x y = d z t := by
  obtain ⟨c,cz,zc,assoc,swap⟩ := (P.pull π).normalize (diag _) (diag _) (diag _)
  change ∀ x y, c x y - c y x = P.O (π x) (π y) at swap
  change ∀ x y z, c x y + c (x+y) z = P.F (π x) (π y) (π z) + c y z + c x (y+z) at assoc
  have flat (x) : c x (L.K u) + c (x+L.K u) (L.K v) =
      c x (L.K v) + c (x+L.K v) (L.K u) := by
    rw [assoc,assoc,L.zero,L.zero,P.last,add_comm (L.K u) (L.K v)]
    have e := swap (L.K u) (L.K v)
    rw [L.zero,L.zero,P.unit] at e
    rw [sub_eq_zero.mp e]
  obtain ⟨p,pz,pu,pv⟩ := L.integrate (fun x => c x (L.K u)) (fun x => c x (L.K v)) flat
  let d := fun x y => c x y + p x + p y - p (x+y)
  have ds : (P.pull π).splits d := by
    intro x y z
    change d x y + d (x+y) z = P.F (π x) (π y) (π z) + d y z + d x (y+z)
    dsimp only [d]
    rw [add_assoc x y z]
    linear_combination (norm := abel) assoc x y z
  have dw (x y) : d x y - d y x = P.O (π x) (π y) := by
    dsimp only [d]
    rw [add_comm x y]
    linear_combination (norm := abel) swap x y
  have changeBy (t) (pt : ∀ x, p (x+L.K t) = p x + c x (L.K t)) (x y) :
      d x (y+L.K t) = d x y := by
    have e := assoc x y (L.K t)
    rw [L.zero,P.last] at e
    dsimp only [d]
    rw [← add_assoc x y (L.K t),pt,pt]
    linear_combination (norm := abel) -e
  have eq (x y z) (h : π y = π z) : d x y = d x z :=
    L.constant (d x) (changeBy u pu x) (changeBy v pv x) y z h
  refine ⟨d,by simp [d,cz,pz],by simp [d,zc,pz],ds,dw,fun x y z t a b => ?_⟩
  rw [eq x y t b]
  have w := dw x t
  rw [a,eq t x z a] at w
  linear_combination (norm := abel) w - dw z t

theorem normalize (L : Periods π) (diag : ∀ x, P.O x x = 0) : Nonempty (Solution P) := by
  obtain ⟨d,first,last,assoc,swap,eq⟩ := P.periodic L diag
  choose r hr using L.onto
  refine ⟨⟨fun x y => d (r x) (r y),fun x => ?_,fun x => ?_,fun x y z => ?_,fun x y => ?_⟩⟩
  · exact (eq _ _ 0 _ (by simp [hr]) rfl).trans (first _)
  · exact (eq _ _ _ 0 rfl (by simp [hr])).trans (last _)
  · have a := assoc (r x) (r y) (r z)
    change _ = P.F (π (r x)) (π (r y)) (π (r z)) + _ + _ at a
    rw [hr,hr,hr,eq (r x+r y) _ (r (x+y)) _ (by simp [hr]) rfl,
      eq _ (r y+r z) _ (r (y+z)) rfl (by simp [hr])] at a
    exact a
  · rw [swap,hr,hr]

end Cocycle
#print axioms Cocycle.normalize
end MonsterRoute.Gluing
