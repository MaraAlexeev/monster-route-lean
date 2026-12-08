import PhaseProduct

/-! Restriction of a categorical axis along an additive homomorphism.
Every product stays an isomorphism, including at repeated labels. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases
universe v u w z
set_option maxHeartbeats 1700000
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {G : Type w} [AddCommGroup G] {J : Type z} [AddCommGroup J]
    (A : Phases C G) (f : J →+ G)

private theorem left_at (i k : G) (e : 0=k) (p : k+i=i) :
    ((A.one ≪≫ eqToIso (congrArg A.obj e)).hom ▷ A.obj i) ≫ A.mul k i i p =
      (λ_ (A.obj i)).hom := by
  subst k
  simpa using A.left i

private theorem right_at (i k : G) (e : 0=k) (p : i+k=i) :
    (A.obj i ◁ (A.one ≪≫ eqToIso (congrArg A.obj e)).hom) ≫ A.mul i k i p =
      (ρ_ (A.obj i)).hom := by
  subst k
  simpa using A.right i

def pull : Phases C J where
  obj i := A.obj (f i)
  one := A.one ≪≫ eqToIso (congrArg A.obj (map_zero f).symm)
  mul i j k p := A.mul (f i) (f j) (f k) ((map_add f i j).symm.trans (congrArg f p))
  left i := A.left_at (f i) (f 0) (map_zero f).symm ((map_add f 0 i).symm.trans (congrArg f (zero_add i)))
  right i := A.right_at (f i) (f 0) (map_zero f).symm ((map_add f i 0).symm.trans (congrArg f (add_zero i)))
  assoc _ _ _ _ _ _ _ _ _ _ := A.assoc _ _ _ _ _ _ _ _ _ _
  comm _ _ _ _ _ := A.comm _ _ _ _ _

theorem pull_onto [Balanced C] (a : A.Onto) : (A.pull f).Onto := by
  intro i j p
  have t : IsIso ((A.pull f).mul i j 0 p) := A.strong a (f i) (f j) (f 0) ((map_add f i j).symm.trans (congrArg f p))
  have e : IsIso ((A.pull f).eval i j p) := by unfold eval;infer_instance
  exact ⟨inferInstance,fun _ => inferInstance⟩

#print axioms pull_onto
end MonsterRoute.OppositeTensor.Phases
