import HuangTests
import VOA.Huang.TensorCatCoherence

/-! Recover both directions of the ordinary comparison from the native
four-point equations. No participating arrow is required to be an iso. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary.Huang
open VOA VOA.Huang VOA.Huang.FusionProduct CategoryTheory
open VOA.Huang.TensorCat (FusionChoice tensorObj tensorHom tensorHom_intertwiner
  FourPointTest IterateSpace ProductSpace AssociatorFamily iterateEvaluation
  productEvaluation)
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    (F : FusionChoice W) {A B X Y P Z : Ordinary W}

def read (A B P : Ordinary W) :
    (tensorObj F (obj A) (obj B) ⟶ obj P) ≃ Arrow A B P :=
  (homEquiv ((F (obj A) (obj B)).universal _ P.act)).toEquiv

/-- The last two fields are supplied by ordinaryFourPointFaithfulness_pbw
and iterate_eq_product_of_small, both before any positivity condition. -/
structure Evaluation (b : AssociatorFamily F) : Prop where
  eval : ∀ X Y Z T (g : tensorObj F X (tensorObj F Y Z) ⟶ T),
    iterateEvaluation F (postcompose (F (tensorObj F X Y) Z).intertwiner T.isMod
      ((b X Y Z).hom ≫ g)) =
    productEvaluation F (postcompose (F X (tensorObj F Y Z)).intertwiner T.isMod g)
  faithful : ∀ X Y Z T, Function.Injective (iterateEvaluation F (X:=X) (Y:=Y) (Z:=Z) (T:=T))
  enlarge : ∀ {X Y Z T} (I : IterateSpace F X Y Z T) (J : ProductSpace F X Y Z T),
    (∀ d, d.coordinate < 1/2 → iterateEvaluation F I d = productEvaluation F J d) →
      iterateEvaluation F I = productEvaluation F J

variable (i : tensorObj F (obj A) (obj B) ⟶ obj P)
    (j : tensorObj F (obj P) (obj X) ⟶ obj Y)
    (k : tensorObj F (obj B) (obj X) ⟶ obj Z)
    (l : tensorObj F (obj A) (obj Z) ⟶ obj Y)

private theorem left (d : FourPointTest (obj A) (obj B) (obj X) (obj Y)) :
    iterateEvaluation F (postcompose (F (tensorObj F (obj A) (obj B)) (obj X)).intertwiner
      (obj Y).isMod (tensorHom F i (𝟙 (obj X)) ≫ j)) d =
    ∑' w : ℂ, d.functional ((read F P X Y j).val (w+d.γ-d.δ-1)
      ((read F A B P i).val (d.α+d.β-w-1) d.x d.y) d.z) *
      (d.coordinate:ℂ)^(w-d.α-d.β) := by
  refine tsum_congr fun w => congrArg (fun x => d.functional x * _) ?_
  exact congrArg j.val (tensorHom_intertwiner F i (𝟙 (obj X))
    (w+d.γ-d.δ-1) ((F (obj A) (obj B)).intertwiner.val (d.α+d.β-w-1) d.x d.y) d.z)

private theorem right (d : FourPointTest (obj A) (obj B) (obj X) (obj Y)) :
    productEvaluation F (postcompose (F (obj A) (tensorObj F (obj B) (obj X))).intertwiner
      (obj Y).isMod (tensorHom F (𝟙 (obj A)) k ≫ l)) d =
    ∑' w : ℂ, d.functional ((read F A Z Y l).val (d.α+w-d.δ-1) d.x
      ((read F B X Z k).val (d.β+d.γ-w-1) d.y d.z)) *
      (1+(d.coordinate:ℂ))^(d.δ-d.α-w) := by
  refine tsum_congr fun w => congrArg (fun x => d.functional x * _) ?_
  exact congrArg l.val (tensorHom_intertwiner F (𝟙 (obj A)) k
    (d.α+w-d.δ-1) d.x ((F (obj B) (obj X)).intertwiner.val (d.β+d.γ-w-1) d.y d.z))

theorem associate {b : AssociatorFamily F} (h : Evaluation F b) :
    tensorHom F i (𝟙 (obj X)) ≫ j =
        (b (obj A) (obj B) (obj X)).hom ≫ tensorHom F (𝟙 (obj A)) k ≫ l ↔
      Agree (read F A B P i) (read F P X Y j) (read F B X Z k) (read F A Z Y l) := by
  let E := tensorObj F (obj A) (obj B)
  let T := F E (obj X)
  let f := tensorHom F (𝟙 (obj A)) k ≫ l
  have eq := h.eval _ _ _ _ f
  rw [small_iff]
  constructor
  · intro e d _
    unfold WeightTest
    rw [← left F i j d,← right F k l d,e]
    exact congrFun eq d
  intro small
  apply (T.universal _ (obj Y).isMod).1
  apply h.faithful _ _ _ _
  refine Eq.trans (h.enlarge _ _ ?_) eq.symm
  intro d lt
  dsimp only [T,E,f]
  rw [left,right]
  exact small d lt

#print axioms associate
end MonsterRoute.OppositeTensor.Ordinary.Huang
