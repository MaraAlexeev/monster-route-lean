import HuangModules
import VOA.Huang.BraidRibbonBraiding

/-! Construct the ordinary dictionary on the actual Huang tensor
products. The heavy closure theorems enter separately, through the
native coherence proofs and three evaluation properties. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary.Huang
open VOA VOA.Huang VOA.Huang.FusionProduct VOA.Huang.BraidingSkew VOA.SkewIntertwiner
open CategoryTheory CategoryTheory.MonoidalCategory Channels
open VOA.Huang.TensorCat (FusionChoice tensorObj tensorHom tensorHom_intertwiner
  AssociatorFamily PentagonOnModes TriangleOnModes monoidalCategoryOfModes)
open VOA.Huang.TensorCat.RepPackaging
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 21000
set_option backward.isDefEq.respectTransparency false
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {A B P : Ordinary W} (F : FusionChoice W)

def send (f : Map A B) : obj A ⟶ obj B := ⟨f.f,f.act⟩

private theorem turn_add (n : ℂ) (j : ℕ) : turn (n+j) = omegaPhase n * (-1:ℂ)^j := by
  unfold turn omegaPhase
  rw [show -(Real.pi*Complex.I)*(n+j+1) = -(Real.pi*Complex.I)*(n+1) +
      (j:ℂ)*(-(Real.pi*Complex.I)) by ring,Complex.exp_add,Complex.exp_nat_mul,
      Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]

theorem exchange (f : tensorObj F (obj A) (obj B) ⟶ obj P)
    (u : A.V) (v : B.V) (n : ℂ) :
    (read F B A P ((TensorCat.BraidRibbon.braiding F (obj B) (obj A)).hom ≫ f)).val n v u =
    ∑ᶠ j : ℕ, (turn (n+j)/(j.factorial:ℂ)) •
      (P.act.Lm1^j) ((read F A B P f).val (n+j) u v) := by
  have h := TensorCat.BraidRibbon.postcompose_braidingP_comp TensorCat.BraidRibbon.Phase.upper F f
  have e := congrArg (fun I : Arrow B A P => I.val n v u) h
  refine e.trans ?_
  change skewModes P.act.Lm1 omegaPhase (read F A B P f).val n v u = _
  rw [skewModes_apply (trunc_of_isIntertwining (read F A B P f).property),sSum,smul_finsum]
  refine finsum_congr fun j => ?_
  rw [sTerm,smul_smul,turn_add,sc,div_eq_mul_inv]
  congr 1
  ring

variable (b : AssociatorFamily F)
    (nat : ∀ {X Y Z X' Y' Z' : TensorCat.Ordinary W}
      (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      tensorHom F (tensorHom F f g) h ≫ (b X' Y' Z').hom =
        (b X Y Z).hom ≫ tensorHom F f (tensorHom F g h))
    (pent : PentagonOnModes F b) (tri : TriangleOnModes F b)
    (braid : @BraidedCategory (TensorCat.Ordinary W) _ (monoidalCategoryOfModes F b nat pent tri))
    (upper : ∀ X Y, @BraidedCategory.braiding _ _ (monoidalCategoryOfModes F b nat pent tri)
      braid X Y = TensorCat.BraidRibbon.braiding F X Y)

include upper in
def correspondence (sr : StronglyRational W) (ev : Evaluation F b) :
    letI := monoidalCategoryOfModes F b nat pent tri
    letI := braid
    Correspondence W (TensorCat.Ordinary W) := by
  letI := monoidalCategoryOfModes F b nat pent tri
  letI := braid
  refine {
    obj := obj
    send := send
    id := fun _ => rfl
    comp := fun _ _ => rfl
    full := ?_
    unit := Iso.refl _
    one := ?_
    small := finite_end
    simple := fun M m => (simple_iff_irreducible _).mpr m
    all := representative
    exactness := fun f hf Y => whisker_epi sr f hf Y
    read := read F _ _ _
    scale := fun _ _ _ _ _ => rfl
    inputs := ?_
    output := fun _ _ _ _ _ => rfl
    action := ?_
    exchange := ?_
    associate := fun i j k l => associate F i j k l ev }
  · intro X Y
    exact ⟨fun _ _ h => Map.ext fun x => congrArg (fun k : obj X ⟶ obj Y => k.val x) h,
      fun f => ⟨⟨f.val,f.property⟩,rfl⟩⟩
  · apply (simple_iff_irreducible _).mpr
    exact (isSimple_iff_adjointModule_isIrreducible W).mp sr.simple
  · intro X X' Y Y' Z a b f n x y
    exact congrArg f.val (tensorHom_intertwiner F (send a) (send b) n x y)
  · intro X
    funext n
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    rw [show (Iso.refl (𝟙_ (TensorCat.Ordinary W))).inv ▷ obj X = 𝟙 _ by
      rw [Iso.refl_inv,id_whiskerRight]]
    exact TensorCat.leftUnitor_intertwiner F (obj X) n u x
  · intro A B P f u v n
    rw [upper]
    exact exchange F f u v n

include upper in
/-- Supply the upstream coherence, evaluation, faithfulness, and small
interval results at their native signatures. The field update in
`small` is definitionally FourPointTest.withCoord. -/
theorem of_native (sr : StronglyRational W)
    (add : @MonoidalPreadditive (TensorCat.Ordinary W) _ _
      (monoidalCategoryOfModes F b nat pent tri))
    (lin : letI := monoidalCategoryOfModes F b nat pent tri
           letI := add
           MonoidalLinear ℂ (TensorCat.Ordinary W))
    (eval : ∀ X Y Z T (g : tensorObj F X (tensorObj F Y Z) ⟶ T),
      TensorCat.iterateEvaluation F (postcompose (F (tensorObj F X Y) Z).intertwiner T.isMod
        ((b X Y Z).hom ≫ g)) =
      TensorCat.productEvaluation F (postcompose (F X (tensorObj F Y Z)).intertwiner T.isMod g))
    (faith : ∀ X Y Z T, Function.Injective
      (TensorCat.iterateEvaluation F (X:=X) (Y:=Y) (Z:=Z) (T:=T)))
    (small : ∀ {X Y Z T} (I : TensorCat.IterateSpace F X Y Z T)
      (J : TensorCat.ProductSpace F X Y Z T) (d : TensorCat.FourPointTest X Y Z T)
      {ε : ℝ}, 0 < ε →
      (∀ (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1), r < ε →
        TensorCat.iterateEvaluation F I {d with coordinate := r, positive := h₀, less_one := h₁} =
        TensorCat.productEvaluation F J {d with coordinate := r, positive := h₀, less_one := h₁}) →
      TensorCat.iterateEvaluation F I d = TensorCat.productEvaluation F J d) :
    HasCorrespondence W := by
  let _ := monoidalCategoryOfModes F b nat pent tri
  let _ := braid
  let _ := add
  let _ := lin
  have ev : Evaluation F b := by
    refine ⟨eval,faith,?_⟩
    intro X Y Z T I J h
    funext d
    refine small I J d (ε := 1/2) (by norm_num) ?_
    intro r h₀ h₁ hi
    exact h {d with coordinate := r, positive := h₀, less_one := h₁} hi
  exact ⟨TensorCat.Ordinary W,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,⟨correspondence F b nat pent tri braid upper sr ev⟩⟩

#print axioms of_native
#print axioms correspondence
end MonsterRoute.OppositeTensor.Ordinary.Huang
