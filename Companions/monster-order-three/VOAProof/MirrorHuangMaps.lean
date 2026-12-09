import MirrorUniversal
import MirrorCoordinates
import VOA.Huang.BraidRibbonBraiding
import VOA.Huang.TensorCatEvaluation

/-! Transfer ordinary tensor identities to concrete operators, using
Huang's actual universal fields, half-turn and four-point evaluations. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang VOA.Huang.FusionProduct VOA.Huang.TensorCat CategoryTheory
open VOA.Huang.TensorCat.BraidRibbon VOA.SkewIntertwiner VOA.Huang.BraidingSkew
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 17000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}
    {P Q R S T N : LWModule U}

abbrev obj (P : LWModule U) : Ordinary U := Ordinary.of P.isMod

def bundle (i : Op P Q N) (h : IsUniversal i) : Product P.isMod Q.isMod where
  carrier := N.carrier
  isMod := N.isMod
  intertwiner := i
  universal := h

variable (F : FusionChoice U)

def arrow (i : Op P Q N) (h : IsUniversal i) :
    tensorObj F (obj P) (obj Q) ≅ obj N :=
  Ordinary.isoOfModuleEquiv (productIso (F (obj P) (obj Q)) (bundle i h))

theorem read (i : Op P Q N) (h : IsUniversal i) (k : ℂ) (u : P.carrier) (v : Q.carrier) :
    (arrow F i h).hom.val ((F (obj P) (obj Q)).intertwiner.1 k u v) = i.1 k u v :=
  productIso_intertwiner (F (obj P) (obj Q)) (bundle i h) k u v

theorem displays (i : Op P Q N) (h : IsUniversal i) :
    postcompose (F (obj P) (obj Q)).intertwiner N.isMod (arrow F i h).hom = i :=
  Subtype.ext (funext fun k => LinearMap.ext fun u => LinearMap.ext fun v => read F i h k u v)

theorem actual_skew (i : Op P Q N) (j : Op Q P N) (p : IsUniversal i) (q : IsUniversal j)
    (a : ℂ) (eq : (braiding F (obj Q) (obj P)).hom ≫ (arrow F i p).hom = a • (arrow F j q).hom) :
    skewModes (Lm1 N.isMod.toWeakModule) omegaPhase i.1 = a • j.1 := by
  have e := postcompose_braidingP_comp BraidRibbon.Phase.upper F (arrow F i p).hom
  change postcompose _ N.isMod ((braiding F (obj Q) (obj P)).hom ≫ (arrow F i p).hom) =
    skewP BraidRibbon.Phase.upper (obj P) (obj Q) (obj N)
      (postcompose (F (obj P) (obj Q)).intertwiner N.isMod (arrow F i p).hom) at e
  rw [eq,map_smul] at e
  let z := skewP BraidRibbon.Phase.upper (obj P) (obj Q) (obj N)
  have h := (congrArg z (displays F i p)).symm.trans
    (e.symm.trans (congrArg (fun k : Op Q P N => a • k) (displays F j q)))
  exact congrArg Subtype.val h

/-- The equation supplied by TensorCat.evalAssoc_fourPoint. -/
def Evaluates (B : AssociatorFamily F) : Prop :=
  ∀ (X Y Z D : Ordinary U) (g : tensorObj F X (tensorObj F Y Z) ⟶ D),
    iterateEvaluation F (postcompose (F (tensorObj F X Y) Z).intertwiner D.isMod
      ((B X Y Z).hom ≫ g)) =
    productEvaluation F (postcompose (F X (tensorObj F Y Z)).intertwiner D.isMod g)

private theorem right_pair (I : Op P T S) (J : Op Q R T)
    (i : IsUniversal I) (j : IsUniversal J) (a b u v x) :
    (arrow F I i).hom.val ((tensorHom F (𝟙 (obj P)) (arrow F J j).hom).val
      ((F (obj P) (tensorObj F (obj Q) (obj R))).intertwiner.1 a u
        ((F (obj Q) (obj R)).intertwiner.1 b v x))) =
      I.1 a u (J.1 b v x) := by
  have h := tensorHom_intertwiner F (𝟙 (obj P)) (arrow F J j).hom a u
    ((F (obj Q) (obj R)).intertwiner.1 b v x)
  refine (congrArg (arrow F I i).hom.val h).trans ?_
  exact (read F I i a u _).trans (congrArg (I.1 a u) (read F J j b v x))

private theorem left_pair (H : Op N R S) (G : Op P Q N)
    (h : IsUniversal H) (g : IsUniversal G) (a b u v x) :
    (arrow F H h).hom.val ((tensorHom F (arrow F G g).hom (𝟙 (obj R))).val
      ((F (tensorObj F (obj P) (obj Q)) (obj R)).intertwiner.1 b
        ((F (obj P) (obj Q)).intertwiner.1 a u v) x)) =
      H.1 b (G.1 a u v) x := by
  have e := tensorHom_intertwiner F (arrow F G g).hom (𝟙 (obj R)) b
    ((F (obj P) (obj Q)).intertwiner.1 a u v) x
  refine (congrArg (arrow F H h).hom.val e).trans ?_
  exact (read F H h b _ x).trans (congrArg (fun y => H.1 b y x) (read F G g a u v))

theorem actual_association (B : AssociatorFamily F) (ev : Evaluates F B)
    (I : Op P T S) (J : Op Q R T) (H : Op N R S) (G : Op P Q N)
    (i : IsUniversal I) (j : IsUniversal J) (h : IsUniversal H) (g : IsUniversal G)
    (a : ℂ) (eq : (B (obj P) (obj Q) (obj R)).hom ≫
      tensorHom F (𝟙 (obj P)) (arrow F J j).hom ≫ (arrow F I i).hom =
      a • (tensorHom F (arrow F G g).hom (𝟙 (obj R)) ≫ (arrow F H h).hom)) :
    Weighted a I J H G := by
  intro α β γ δ u v x f hu hv hx hf t lo hi
  let d : FourPointTest (obj P) (obj Q) (obj R) (obj S) :=
    ⟨α,β,γ,δ,u,v,x,f,hu,hv,hx,hf,t,lo,hi⟩
  have e := congrFun (ev (obj P) (obj Q) (obj R) (obj S)
    (tensorHom F (𝟙 (obj P)) (arrow F J j).hom ≫ (arrow F I i).hom)) d
  rw [eq] at e
  unfold iterateEvaluation productEvaluation iterateWeightTerm productWeightTerm at e
  rw [← tsum_mul_left]
  refine Eq.trans ?_ (Eq.trans e.symm ?_)
  · refine tsum_congr fun w => ?_
    exact congrArg (fun y => f y * (1+(t:ℂ))^(δ-α-w))
      (right_pair F I J i j (α+w-δ-1) (β+γ-w-1) u v x).symm
  refine tsum_congr fun w => ?_
  have p := congrArg (fun y => f (a • y) * (t:ℂ)^(w-α-β))
    (left_pair F H G h g (α+β-w-1) (w+γ-δ-1) u v x)
  refine p.trans ?_
  rw [map_smul,smul_eq_mul,mul_assoc]

#print axioms actual_skew
#print axioms actual_association
end MonsterRoute.Reflection.Single.Series.Native
end
