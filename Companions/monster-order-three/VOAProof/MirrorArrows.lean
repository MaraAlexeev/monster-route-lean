import MirrorPaths
import MirrorProduct
import MirrorOrdinary

/-! Two genuine intertwining arrows with complementary fractional
residues. Their tensor product has integer powers. This file reads
its product and iterate matrix coefficients in the two factors,
including when the prescribed total mode is unsupported. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Series
open VOA Module TensorProduct Crossing Channels VOA.Huang.MatrixCoeff
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {U : VertexOperatorAlgebra A} {V : VertexOperatorAlgebra B}

structure Edge (P Q R : LWModule U) (X Y Z : LWModule V) where
  p : ℂ
  I : IntertwiningModes P.carrier Q.carrier R.carrier
  J : IntertwiningModes X.carrier Y.carrier Z.carrier
  first : IsIntertwiningOperator P.isMod Q.isMod R.isMod I
  second : IsIntertwiningOperator X.isMod Y.isMod Z.isMod J
  shift : ∃ d : ℤ, p = P.h+Q.h-R.h+d
  other : ∃ d : ℤ, -p = X.h+Y.h-Z.h+d

variable {P Q R S T : LWModule U} {X Y Z W N : LWModule V}

abbrev Vec (P : LWModule U) (X : LWModule V) := P.carrier ⊗[ℂ] X.carrier

namespace Edge

def field (e : Edge P Q R X Y Z) : Field (Vec P X) (Vec Q Y) (Vec R Z) :=
  (shifted e.first e.p).product (shifted e.second (-e.p))

theorem off (e : Edge P Q R X Y Z) (a : ℂ)
    (n : a ∉ Set.range (fun j : ℤ => e.p-j-1)) (u v) : e.I a u v = 0 := by
  apply weight_coset e.first a _ u v
  obtain ⟨d,h⟩ := e.shift
  rintro ⟨k,rfl⟩
  exact n ⟨d+k,by dsimp only;rw [h,Int.cast_add];ring⟩

def series (F : ℂ → ℂ → ℂ) (σ p : ℂ) (i : ℤ) := F (p-i-1) (σ-(p-i-1))
def reverse (F : ℂ → ℂ → ℂ) (σ p : ℂ) (i : ℤ) := F (σ-(p-i-1)) (p-i-1)

theorem read_product (e : Edge P T S X N W) (d : Edge Q R T Y Z N)
    (u v x y z w) (f : S.carrier →ₗ[ℂ] ℂ) (g : W.carrier →ₗ[ℂ] ℂ)
    (σ τ : ℂ) (i k : ℤ) (sum : σ+τ = -(i:ℂ)-k-4)
    (grade : ∀ a b, a+b ≠ σ → prodCoeff e.I d.I f u v x a b = 0) :
    let value := pair f g (e.field.atPower i (u ⊗ₜ[ℂ] y)
      (d.field.atPower k (v ⊗ₜ[ℂ] z) (x ⊗ₜ[ℂ] w)))
    let F := prodCoeff e.I d.I f u v x
    let G := prodCoeff e.J d.J g y z w
    value = conv (series F σ e.p) (series G τ (-e.p)) i ∧
    value = conv (reverse F σ d.p) (reverse G τ (-d.p)) k := by
  unfold field
  rw [Field.pure (shifted d.first d.p)]
  exact read_paths (fun a t => f (e.I a u t)) (fun b => d.I b v x)
    (fun a t => g (e.J a y t)) (fun b => d.J b z w)
    (fun n => (pair f g).comp (e.field.atPower n (u ⊗ₜ[ℂ] y))) e.p d.p σ
    ((shifted d.first d.p).cut v x) ((shifted d.second (-d.p)).cut z w)
    (fun n t s => Field.read _ _ f g u y t s n) grade
    (fun a b n => by rw [e.off a n,map_zero])
    (fun a b n => by rw [d.off b n,map_zero,map_zero]) i k τ sum

theorem read_iterate (e : Edge T R S N Z W) (d : Edge P Q T X Y N)
    (u v x y z w) (f : S.carrier →ₗ[ℂ] ℂ) (g : W.carrier →ₗ[ℂ] ℂ)
    (σ τ : ℂ) (i k : ℤ) (sum : σ+τ = -(i:ℂ)-k-4)
    (grade : ∀ a b, a+b ≠ σ → iterCoeff e.I d.I f u v x a b = 0) :
    pair f g (e.field.atPower i (d.field.atPower k (u ⊗ₜ[ℂ] y) (v ⊗ₜ[ℂ] z)) (x ⊗ₜ[ℂ] w)) =
      conv (series (iterCoeff e.I d.I f u v x) σ d.p)
        (series (iterCoeff e.J d.J g y z w) τ (-d.p)) k := by
  unfold field
  rw [Field.pure (shifted d.first d.p)]
  exact (read_paths (fun a t => f (e.I a t x)) (fun b => d.I b u v)
    (fun a t => g (e.J a t w)) (fun b => d.J b y z)
    (fun n => (pair f g).comp ((e.field.atPower n).flip (x ⊗ₜ[ℂ] w))) e.p d.p σ
    ((shifted d.first d.p).cut u v) ((shifted d.second (-d.p)).cut y z)
    (fun n t s => Field.read _ _ f g t s x w n)
    (fun a b n => grade b a (by rwa [add_comm]))
    (fun a b n => by rw [e.off a n,map_zero])
    (fun a b n => by rw [d.off b n,map_zero,LinearMap.zero_apply,map_zero]) i k τ sum).2

#print axioms read_product
#print axioms read_iterate
end Edge
end MonsterRoute.Reflection.Single.Series
end
