import HalfAssoc

/-! Finite support and additivity for the arbitrary-denominator Jacobi identity.
The fields here are arbitrary truncated linear fields. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open MonsterRoute.Fractional.Column (Trunc)
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ)
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M) (Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N)


def left (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) • (Z u (l*n+k-i*n) (Y v (m+i*n) x) -
    negOnePow l • Z v (l*n+m-i*n) (Y u (k+i*n) x))

def right (u v : A) (x : M) (l k m : ℤ) (i : ℕ) :=
  cbinom ((k:ℂ)/n) i • Z (V.smul u (l+i) v) (k+m-i*n) x

def identity (u v : A) (x : M) (l k m : ℤ) : Prop :=
  (∑ᶠ i, left n Y Z u v x l k m i) = ∑ᶠ i, right n V Z u v x l k m i

variable {n} [NeZero n]

theorem left_fin (cut : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (left n Y Z u v x l k m)).Finite := by
  obtain ⟨a,ha⟩ := cut u x
  obtain ⟨b,hb⟩ := cut v x
  apply (Set.finite_Icc (0:ℤ) (max (a-k) (b-m))).subset
  intro i hi
  by_contra out
  apply hi
  unfold left
  rcases lt_or_ge i 0 with neg|pos
  · rw [cbz_apply_neg _ neg,mul_zero,zero_smul]
  · simp only [Set.mem_Icc] at out
    have pn := NeZero.pos n
    have ge : i ≤ i*n := le_mul_of_one_le_right pos (by omega)
    rw [hb _ (by omega),ha _ (by omega),map_zero,map_zero,smul_zero,sub_zero,smul_zero]

omit [NeZero n] in
theorem right_fin (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (right n V Z u v x l k m)).Finite := by
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  apply (Set.finite_Iic (b-l).toNat).subset
  intro i hi
  by_contra out
  apply hi
  simp only [Set.mem_Iic] at out
  simp [right,hb (l+i) (by omega)]

variable {V Y Z}

theorem add_identity {u v a b c d : A} {x y z : M} {l k m : ℤ}
    (cut : Trunc Y)
    (L : ∀ i, left n Y Z u v x l k m i = left n Y Z a b y l k m i + left n Y Z c d z l k m i)
    (R : ∀ i, right n V Z u v x l k m i = right n V Z a b y l k m i + right n V Z c d z l k m i)
    (h : identity n V Y Z a b y l k m) (t : identity n V Y Z c d z l k m) :
    identity n V Y Z u v x l k m := by
  unfold identity at *
  simp_rw [L,R]
  rw [finsum_add_distrib (left_fin (n := n) Y Z cut _ _ _ _ _ _) (left_fin (n := n) Y Z cut _ _ _ _ _ _),
      finsum_add_distrib (right_fin (n := n) V Z _ _ _ _ _ _) (right_fin (n := n) V Z _ _ _ _ _ _),h,t]

theorem add_first {u a v : A} {x : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity n V Y Z u v x l k m) (t : identity n V Y Z a v x l k m) :
    identity n V Y Z (u+a) v x l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
    module
  · intro i
    simp only [right,PreVertexAlgebra.smul_add_left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem add_second {u v b : A} {x : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity n V Y Z u v x l k m) (t : identity n V Y Z u b x l k m) :
    identity n V Y Z u (v+b) x l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
    module
  · intro i
    simp only [right,PreVertexAlgebra.smul_add_right,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem add_last {u v : A} {x y : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity n V Y Z u v x l k m) (t : identity n V Y Z u v y l k m) :
    identity n V Y Z u v (x+y) l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,smul_add]
    module
  · intro i
    simp only [right,map_add,smul_add]

#print axioms add_identity
end MonsterRoute.Fractional.Native
