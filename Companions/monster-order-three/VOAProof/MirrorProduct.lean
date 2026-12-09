import MirrorSeries
import MirrorSeparation

/-! Form the actual bilinear tensor field from two genuine ordinary
intertwiners. We index by integer powers after opposite fractional
shifts. Translation on the tensor product follows from both ordinary
derivative identities. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

structure Field (P Q R : Type) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R] where
  atPower : ℤ → P →ₗ[ℂ] Q →ₗ[ℂ] R
  cut : ∀ u x, Bound (fun i => atPower i u x)

variable {P Q R X Y Z : Type}
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

namespace Field
variable (I : Field P Q R) (J : Field X Y Z)

def coeff (u x v y k) :=
  tensorCoeff (fun i => I.atPower i u v) (fun i => J.atPower i x y) k

def right (k : ℤ) (u : P) (x : X) : Q →ₗ[ℂ] Y →ₗ[ℂ] (R ⊗[ℂ] Z) :=
  LinearMap.mk₂ ℂ (fun v y => I.coeff J u x v y k)
    (by
      intro v w y
      simp only [coeff,map_add]
      exact add_left (I.cut u v) (I.cut u w) (J.cut x y) k)
    (by intro c v y; simp only [coeff,map_smul];exact scale_left _ _ _ _)
    (by
      intro v y z
      simp only [coeff,map_add]
      exact add_right (I.cut u v) (J.cut x y) (J.cut x z) k)
    (by intro c v y; simp only [coeff,map_smul];exact scale_right _ _ _ _)

def both (k : ℤ) : P →ₗ[ℂ] X →ₗ[ℂ] (Q ⊗[ℂ] Y) →ₗ[ℂ] (R ⊗[ℂ] Z) :=
  LinearMap.mk₂ ℂ (fun u x => TensorProduct.lift (I.right J k u x))
    (by
      intro u w x
      apply TensorProduct.ext'
      intro v y
      simp only [LinearMap.add_apply,TensorProduct.lift.tmul,right,LinearMap.mk₂_apply,coeff,map_add]
      exact add_left (I.cut u v) (I.cut w v) (J.cut x y) k)
    (by
      intro c u x
      apply TensorProduct.ext'
      intro v y
      simp only [LinearMap.smul_apply,TensorProduct.lift.tmul,right,LinearMap.mk₂_apply,coeff,map_smul]
      exact scale_left _ _ _ _)
    (by
      intro u x z
      apply TensorProduct.ext'
      intro v y
      simp only [LinearMap.add_apply,TensorProduct.lift.tmul,right,LinearMap.mk₂_apply,coeff,map_add]
      exact add_right (I.cut u v) (J.cut x y) (J.cut z y) k)
    (by
      intro c u x
      apply TensorProduct.ext'
      intro v y
      simp only [LinearMap.smul_apply,TensorProduct.lift.tmul,right,LinearMap.mk₂_apply,coeff,map_smul]
      exact scale_right _ _ _ _)

def product : Field (P ⊗[ℂ] X) (Q ⊗[ℂ] Y) (R ⊗[ℂ] Z) where
  atPower k := TensorProduct.lift (I.both J k)
  cut := by
    intro u v
    induction u using TensorProduct.inductionOn with
    | add x y a b => simpa only [map_add,LinearMap.add_apply] using a.add b
    | tmul x y =>
      induction v using TensorProduct.inductionOn with
      | add z w a b => simpa only [map_add] using a.add b
      | tmul z w =>
        simp only [TensorProduct.lift.tmul,both,LinearMap.mk₂_apply,right,coeff]
        exact bounded (I.cut x z) (J.cut y w)

theorem pure (u x v y k) :
    (I.product J).atPower k (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y) = I.coeff J u x v y k := by
  simp only [product,TensorProduct.lift.tmul,both,LinearMap.mk₂_apply,right]

theorem read (f : R →ₗ[ℂ] ℂ) (g : Z →ₗ[ℂ] ℂ) (u x v y k) :
    pair f g ((I.product J).atPower k (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y)) =
      ∑ᶠ i, f (I.atPower i u v) * g (J.atPower (k-i) x y) := by
  rw [pure,coeff,tensorCoeff,map_finsum _ (finite (I.cut u v) (J.cut x y) k)]
  refine finsum_congr fun i => ?_
  simp [pair,mul_comm]

theorem differentiated (p : ℂ) (B : End ℂ P) (C : End ℂ X)
    (l : ∀ u i, I.atPower i (B u) = ((i:ℂ)+1-p) • I.atPower (i+1) u)
    (r : ∀ x i, J.atPower i (C x) = ((i:ℂ)+1+p) • J.atPower (i+1) x)
    (u v k) :
    (I.product J).atPower k ((B.rTensor X + C.lTensor P) u) v =
      ((k:ℂ)+1) • (I.product J).atPower (k+1) u v := by
  induction u using TensorProduct.inductionOn with
  | add x y a b => rw [map_add,map_add,LinearMap.add_apply,a,b,map_add,LinearMap.add_apply,smul_add]
  | tmul u x =>
    induction v using TensorProduct.inductionOn with
    | add y z a b => rw [map_add,a,b,map_add,smul_add]
    | tmul v y =>
      rw [LinearMap.add_apply,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,map_add,LinearMap.add_apply,
        pure,pure,pure]
      exact derivative (I.cut _ _) (I.cut _ _) (J.cut _ _) (J.cut _ _) p
        (fun i => by rw [l,LinearMap.smul_apply])
        (fun i => by rw [r,LinearMap.smul_apply]) k

end Field

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}
    {T : OrdVModule U P} {S : OrdVModule U Q} {H : OrdVModule U R}
    {L : OrdVModule V X} {M : OrdVModule V Y} {N : OrdVModule V Z}
    {I : IntertwiningModes P Q R} {J : IntertwiningModes X Y Z}

def shifted (i : IsIntertwiningOperator T S H I) (p : ℂ) : Field P Q R where
  atPower k := I (p-k-1)
  cut := by
    intro u v
    obtain ⟨m,h⟩ := i.truncation u v (p-1)
    refine ⟨-m,fun k t => ?_⟩
    dsimp only;rw [show p-(k:ℂ)-1 = p-1+((-k:ℤ):ℂ) by push_cast;ring]
    exact h _ (by omega)

theorem shift_derivative (i : IsIntertwiningOperator T S H I) (p : ℂ) (u k) :
    (shifted i p).atPower k (T.Lm1 u) =
      ((k:ℂ)+1-p) • (shifted i p).atPower (k+1) u := by
  simp only [shifted]
  rw [i.L_neg_one]
  push_cast
  ring_nf

theorem translation (i : IsIntertwiningOperator T S H I) (j : IsIntertwiningOperator L M N J)
    (p : ℂ) (u v k) :
    ((shifted i p).product (shifted j (-p))).atPower k ((T.Lm1.rTensor X + L.Lm1.lTensor P) u) v =
      ((k:ℂ)+1) • ((shifted i p).product (shifted j (-p))).atPower (k+1) u v := by
  exact Field.differentiated _ _ p _ _ (shift_derivative i p)
    (fun x b => by simpa using shift_derivative j (-p) x b) _ _ _

#print axioms translation
#print axioms Field.read
end MonsterRoute.Reflection.Single.Series
end
