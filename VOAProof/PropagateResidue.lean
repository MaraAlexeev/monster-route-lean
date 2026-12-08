import InnerResidue
import ResidueBalance
import UnwrapResidue
import DeepResidue

/-! The Jacobi identity at an observation propagates across any
one extra insertion. No locality or associativity on unobserved
outputs is assumed. -/
noncomputable section
namespace MonsterRoute.Fractional.Residue
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Module Jet
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M N : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {V : VertexOperatorAlgebra A} {g : Aut V} {n : ℕ} [NeZero n]
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {f : M →ₗ[ℂ] N}


theorem propagate (H : Reads n g Y f) (w : A) (h : ℤ)
    {u v k m} (ok : Allowed g n u k) (ov : Allowed g n v m) (x : M) (l : ℤ) :
    P n Y (view Y f w h) u v x l k m -
      negOnePow l • P n Y (view Y f w h) v u x l m k =
      I n V Y (view Y f w h) u v x l k m := by
  let F := fun (L : M →ₗ[ℂ] N) i j => P n Y L u v x l i j
  let G := fun (L : M →ₗ[ℂ] N) i j => P n Y L v u x l j i
  let R := fun (L : M →ₗ[ℂ] N) i j => I n V Y L u v x l i j
  let D := fun (L : M →ₗ[ℂ] N) i j => F L i j - negOnePow l • G L i j
  have zf : ∀ i j, F 0 i j = 0 := by simp [F,P,Jet.zero]
  have zg : ∀ i j, G 0 i j = 0 := by simp [G,P,Jet.zero]
  have zr : ∀ i j, R 0 i j = 0 := by simp [R,I,Jet.zero]
  have zd : ∀ i j, D 0 i j = 0 := by simp [D,zf,zg]
  apply sub_eq_zero.mp
  suffices D (view Y f w h) k m - (1:ℂ) • R (view Y f w h) k m = 0 by
    simpa only [one_smul] using this
  refine unwrap H w u v (fun L i j => D L i j - (1:ℂ) • R L i j)
    (by simp [zd,zr]) ?_ h k m ok ov
  intro t i j ai bj
  obtain ⟨a,b,la,lb,lc⟩ := deep H u v l i j
  refine ⟨a,b,?_⟩
  rw [wrap_linear H w a b t i j D R 1 zd zr,one_smul]
  unfold D
  rw [wrap_linear H w a b t i j F G (negOnePow l) zf zg]
  unfold F G R
  rw [reverse_wrap H w a b t i j (fun L s r => P n Y L v u x l s r)
      (by simp [P,Jet.zero]),
    second H ai bj w x a b l t la lb,second H bj ai w x b a l t lb la,
    inner_slide H ai bj w x a b l t lc,last_swap n Y f x t i j a b]
  rw [← balance V _ u v w a b l]
  have sq : negOnePow l * negOnePow l = 1 := sgn_mul_self l
  simp only [smul_sub,smul_smul]
  rw [show negOnePow l * (negOnePow b * negOnePow a * negOnePow l) =
    negOnePow a * negOnePow b by linear_combination negOnePow a * negOnePow b * sq]
  module

#print axioms propagate
end MonsterRoute.Fractional.Residue
end
