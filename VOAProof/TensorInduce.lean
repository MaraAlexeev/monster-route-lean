import PhaseAxes

/-! Induce along an invertible object by tensoring to the right.
Monodromy of each acting phase is constant across this orbit. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
universe v u w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G]
    (A : Phases C G) (X : C)

def induced (i j k : G) (p : i+j=k) :
    A.obj i ⊗ (A.obj j ⊗ X) ⟶ A.obj k ⊗ X :=
  (α_ _ _ _).inv ≫ (A.mul i j k p ▷ X)

theorem induced_assoc (i j k d e f : G) (p : i+j=d) (q : j+k=e) (r : d+k=f) (t : i+e=f) :
    (A.mul i j d p ▷ (A.obj k ⊗ X)) ≫ A.induced X d k f r =
      (α_ _ _ _).hom ≫ (A.obj i ◁ A.induced X j k e q) ≫ A.induced X i e f t := by
  unfold induced
  rw [associator_inv_naturality_left_assoc,← comp_whiskerRight,A.assoc i j k d e f p q r t,
    comp_whiskerRight,comp_whiskerRight]
  monoidal

theorem induced_unit (i : G) :
    (A.one.hom ▷ (A.obj i ⊗ X)) ≫ A.induced X 0 i i (zero_add _) =
      (λ_ (A.obj i ⊗ X)).hom := by
  rw [induced,associator_inv_naturality_left_assoc,← comp_whiskerRight,A.left]
  monoidal

variable [Balanced C] (a : A.Onto)
include a

theorem induced_iso (i j k : G) (p : i+j=k) : IsIso (A.induced X i j k p) := by
  let _ := A.strong a i j k p
  unfold induced
  infer_instance

theorem loop_self (i j : G) : loop (A.obj i) (A.obj j) = 𝟙 _ := by
  let _ := A.strong a i j (i+j) rfl
  apply (cancel_mono (A.mul i j (i+j) rfl)).mp
  rw [loop,Category.assoc,A.comm j i _ (add_comm ..) rfl,A.comm i j _ rfl,Category.id_comp]

theorem loop_induced (i j : G) {s : End (𝟙_ C)}
    (h : loop (A.obj i) X = act s _) :
    loop (A.obj i) (A.obj j ⊗ X) = act s _ := by
  have e : loop (A.obj j) (A.obj i) = act 1 _ := by rw [A.loop_self a,unit]
  exact swap (by simpa only [mul_one] using product e (swap h))

variable {Y : C} (inv : X ⊗ Y ≅ 𝟙_ C)
include inv

def monodromy (i : G) : End (𝟙_ C) :=
  (scalar (inverseProduct (A.inverse a i) inv) (loop (A.obj i) X)).choose

theorem monodromy_spec (i : G) : loop (A.obj i) X = act (A.monodromy X a inv i) _ :=
  (scalar (inverseProduct (A.inverse a i) inv) (loop (A.obj i) X)).choose_spec.symm

theorem monodromy_add (i j : G) :
    A.monodromy X a inv (i+j) = A.monodromy X a inv j * A.monodromy X a inv i := by
  let _ := A.strong a i j (i+j) rfl
  apply faithful _ _ (inverseProduct (A.inverse a (i+j)) inv)
  rw [← A.monodromy_spec X a inv]
  exact transport (asIso (A.mul i j (i+j) rfl))
    (product (A.monodromy_spec X a inv i) (A.monodromy_spec X a inv j))

theorem monodromy_pow (i : G) {n : ℕ} (e : n • i = 0) :
    (A.monodromy X a inv i)^n = 1 :=
  periodic (A.period a i e) inv (A.monodromy_spec X a inv i)

#print axioms induced_assoc
#print axioms loop_induced
#print axioms monodromy_add
end MonsterRoute.OppositeTensor.Phases
