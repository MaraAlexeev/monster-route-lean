import ColumnFactor
import GluedVOA

/-! Integral specialization of the finite-support argument from
HalfJacobi. This keeps both sums indexed by integers as required
by WeakModule.jacobi. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Integral
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (V : VertexOperatorAlgebra A) (Y : A →ₗ[ℂ] ℤ → End ℂ M)

def Trunc := ∀ u x, ∃ K : ℤ, ∀ k, K ≤ k → Y u k x = 0

def left (u v : A) (x : M) (l k m i : ℤ) :=
  (negOnePow i * cbz l i) • (Y u (l+k-i) (Y v (m+i) x) -
    negOnePow l • Y v (l+m-i) (Y u (k+i) x))

def right (u v : A) (x : M) (l k m : ℤ) (i : ℤ) :=
  cbz k i • Y (V.smul u (l+i) v) (k+m-i) x

def identity (u v : A) (x : M) (l k m : ℤ) : Prop :=
  (∑ᶠ i, left Y u v x l k m i) = ∑ᶠ i, right V Y u v x l k m i

theorem left_fin (cut : Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (left Y u v x l k m)).Finite := by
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
    rw [hb _ (by omega),ha _ (by omega),map_zero,map_zero,smul_zero,sub_zero,smul_zero]

theorem right_fin (u v : A) (x : M) (l k m : ℤ) :
    (Function.support (right V Y u v x l k m)).Finite := by
  obtain ⟨b,hb⟩ := V.toPreVertexAlgebra.smul_eventually_zero u v
  apply (Set.finite_Icc (0:ℤ) (b-l)).subset
  intro i hi
  by_contra out
  apply hi
  rcases lt_or_ge i 0 with neg|pos
  · rw [right,cbz_apply_neg _ neg,zero_smul]
  simp only [Set.mem_Icc] at out
  simp [right,hb (l+i) (by omega)]

variable {V Y}

theorem add_identity {u v a b c d : A} {x y z : M} {l k m : ℤ}
    (cut : Trunc Y)
    (L : ∀ i, left Y u v x l k m i = left Y a b y l k m i + left Y c d z l k m i)
    (R : ∀ i, right V Y u v x l k m i = right V Y a b y l k m i + right V Y c d z l k m i)
    (h : identity V Y a b y l k m) (t : identity V Y c d z l k m) :
    identity V Y u v x l k m := by
  unfold identity at *
  simp_rw [L,R]
  rw [finsum_add_distrib (left_fin Y cut _ _ _ _ _ _) (left_fin Y cut _ _ _ _ _ _),
      finsum_add_distrib (right_fin V Y _ _ _ _ _ _) (right_fin V Y _ _ _ _ _ _),h,t]

theorem add_first {u a v : A} {x : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity V Y u v x l k m) (t : identity V Y a v x l k m) :
    identity V Y (u+a) v x l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
    module
  · intro i
    simp only [right,PreVertexAlgebra.smul_add_left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem add_second {u v b : A} {x : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity V Y u v x l k m) (t : identity V Y u b x l k m) :
    identity V Y u (v+b) x l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]
    module
  · intro i
    simp only [right,PreVertexAlgebra.smul_add_right,map_add,Pi.add_apply,LinearMap.add_apply,smul_add]

theorem add_last {u v : A} {x y : M} {l k m : ℤ} (cut : Trunc Y)
    (h : identity V Y u v x l k m) (t : identity V Y u v y l k m) :
    identity V Y u v (x+y) l k m := by
  refine add_identity cut ?_ ?_ h t
  · intro i
    simp only [left,map_add,smul_add]
    module
  · intro i
    simp only [right,map_add,smul_add]

#print axioms add_identity
end MonsterRoute.Reflection.Single.Integral
