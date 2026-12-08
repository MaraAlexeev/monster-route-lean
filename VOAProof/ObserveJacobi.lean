import NativeWeak

/-! Test Jacobi through any linear observation. A projection need
not intertwine any actions or respect a grading. -/
noncomputable section
namespace MonsterRoute.Fractional.Native
open VOA VOA.VertexOperatorAlgebra Module
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    (Y : A →ₗ[ℂ] ℤ → End ℂ M) (f : M →ₗ[ℂ] N)

def post : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N where
  toFun u k := f.comp (Y u k)
  map_add' u v := by ext k x; simp
  map_smul' a u := by ext k x; simp

theorem project (cut : Column.Trunc Y) (u v : A) (x : M) (l k m : ℤ) :
    identity n V Y (post Y f) u v x l k m ↔
      f (∑ᶠ i, left n Y Y u v x l k m i) = f (∑ᶠ i, right n V Y u v x l k m i) := by
  rw [map_finsum f (left_fin Y Y cut _ _ _ _ _ _),
    map_finsum f (right_fin V Y _ _ _ _ _ _)]
  simp only [identity,left,right,map_smul,map_sub,post,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply]

variable {Y} {Z : A →ₗ[ℂ] ℤ → M →ₗ[ℂ] N}

/-- The outer numerator can be chosen uniformly in both free indices. -/
theorem one_of_identity (cut : Column.Trunc Y) {a : ℕ} (u v : A) (x : M)
    (jac : ∀ l k m : ℤ, (k+a)%n = 0 → identity n V Y Z u v x l k m) :
    ∃ K : ℤ, (K+a)%n = 0 ∧ ∀ l m,
      forward n Y Z u v x l K m = iterate n V Z u v x l K m := by
  obtain ⟨b,hb⟩ := cut u x
  let K := ((b+a).toNat:ℤ)*n-a
  have ok : (K+a)%n = 0 := by simp [K]
  have big : b ≤ K := by
    have pn := NeZero.pos n
    have ge : ((b+a).toNat:ℤ) ≤ ((b+a).toNat:ℤ)*n :=
      le_mul_of_one_le_right (by omega) (by omega)
    unfold K
    omega
  refine ⟨K,ok,fun l m => ?_⟩
  have h := jac l K m ok
  unfold identity at h
  rw [left_eq (n := n) Y Z cut,
    vanish_ordered (n := n) v u x l m K (fun t ht => hb t (big.trans ht)),
    smul_zero,sub_zero] at h
  exact h

#print axioms project
#print axioms one_of_identity
end MonsterRoute.Fractional.Native
end
