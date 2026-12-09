import MirrorTests
import MirrorVacuum
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Product functionals separate tensor coefficients even for
infinite-dimensional factors. Spanning input sets and separating
output families can therefore be chosen independently on each
factor of each summand. -/
noncomputable section
open scoped TensorProduct
namespace MonsterRoute.Reflection.Single.Crossing
open Channels Module TensorProduct
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
variable {P Q M : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup M] [Module ℂ M]

def pair (f : P →ₗ[ℂ] ℂ) (g : Q →ₗ[ℂ] ℂ) : (P ⊗[ℂ] Q) →ₗ[ℂ] ℂ :=
  f.comp ((TensorProduct.rid ℂ P).toLinearMap.comp (g.lTensor P))

theorem separates {F : Set (P →ₗ[ℂ] ℂ)} {G : Set (Q →ₗ[ℂ] ℂ)}
    (s : Separates F) (t : Separates G)
    (x y : P ⊗[ℂ] Q) (h : ∀ f ∈ F, ∀ g ∈ G, pair f g x = pair f g y) : x = y := by
  let left (f : P →ₗ[ℂ] ℂ) := (TensorProduct.lid ℂ Q).toLinearMap.comp (f.rTensor Q)
  let right (g : Q →ₗ[ℂ] ℂ) := (TensorProduct.rid ℂ P).toLinearMap.comp (g.lTensor P)
  have exchange (f : P →ₗ[ℂ] ℂ) (g : Q →ₗ[ℂ] ℂ) (z : P ⊗[ℂ] Q) : g (left f z) = f (right g z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [left,right,mul_comm]
    | add a b u v => rw [map_add,map_add,map_add,map_add,u,v]
  have e (g) (m : g ∈ G) : right g x = right g y :=
    s _ _ fun f w => h f w g m
  have a (f) : left f x = left f y := t _ _ (fun g m => by rw [exchange,exchange,e g m])
  let b := Module.Free.chooseBasis ℂ P
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := Q) b
  have coord (i z) : E z i = left (b.coord i) z := by
    induction z using TensorProduct.inductionOn with
    | tmul p q => simp [E,left]
    | add p q u v => rw [map_add,Finsupp.add_apply,map_add,u,v]
  exact E.injective (Finsupp.ext fun i => (coord i x).trans ((a _).trans (coord i y).symm))

theorem span_tensors {I : Set P} {J : Set Q} (u : Submodule.span ℂ I = ⊤)
    (v : Submodule.span ℂ J = ⊤) (j : P ⊗[ℂ] Q →ₗ[ℂ] M) (z : P ⊗[ℂ] Q) :
    j z ∈ Submodule.span ℂ {x | ∃ p ∈ I, ∃ q ∈ J, x = j (p ⊗ₜ[ℂ] q)} := by
  let S := Submodule.span ℂ {x | ∃ p ∈ I, ∃ q ∈ J, x = j (p ⊗ₜ[ℂ] q)}
  induction z using TensorProduct.inductionOn with
  | add a b h k => rw [map_add];exact S.add_mem h k
  | tmul p q =>
    have mp : p ∈ Submodule.span ℂ I := by rw [u];trivial
    have mq : q ∈ Submodule.span ℂ J := by rw [v];trivial
    suffices h : Submodule.span ℂ I ≤ S.comap (j.comp ((TensorProduct.mk ℂ P Q).flip q)) from h mp
    refine Submodule.span_le.mpr (fun a ha => ?_)
    suffices h : Submodule.span ℂ J ≤ S.comap (j.comp (TensorProduct.mk ℂ P Q a)) from h mq
    exact Submodule.span_le.mpr fun b hb => Submodule.subset_span ⟨a,ha,b,hb,rfl⟩

variable {n : ℕ} [NeZero n] {V : ZMod n → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (D : Packet V M)

theorem total (z : M) : ∑ i, D.inc i (D.proj i z) = z := by
  refine D.by_tensor (fun x => ∑ i, D.inc i (D.proj i x) = x) (by simp)
    (fun x y a b => by simp only [map_add,Finset.sum_add_distrib,a,b]) ?_ z
  intro j p q
  rw [Finset.sum_eq_single j,D.same]
  · intro i _ ne
    rw [D.other i j ne,map_zero]
  · simp

theorem packet_separates (F : ∀ i, Set (V i →ₗ[ℂ] ℂ)) (G : Set (Lattice.Lat n →ₗ[ℂ] ℂ))
    (s : ∀ i, Separates (F i)) (t : Separates G) :
    Separates {p | ∃ i, ∃ f ∈ F i, ∃ g ∈ G, p = (pair f g).comp (D.proj i)} := by
  intro x y h
  have e (i) : D.proj i x = D.proj i y :=
    separates (s i) t _ _ (fun f a g b => h _ ⟨i,f,a,g,b,rfl⟩)
  exact (total D x).symm.trans ((Finset.sum_congr rfl fun i _ => congrArg (D.inc i) (e i)).trans (total D y))

#print axioms span_tensors
#print axioms packet_separates
end MonsterRoute.Reflection.Single.Crossing
end
