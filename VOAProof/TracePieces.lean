import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! Trace on a decomposed grade. The operator may move vectors among
the separate summands. Only the diagonal blocks are required. -/
noncomputable section
namespace MonsterRoute.Three
open Module
open scoped TensorProduct
universe u

structure Block where
  space : Type
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  [fd : FiniteDimensional ℂ space]
  op : End ℂ space

attribute [instance] Block.add Block.mod Block.fd

def Block.tr (b : Block) := LinearMap.trace ℂ b.space b.op

def Block.tensor (a b : Block) : Block where
  space := a.space ⊗[ℂ] b.space
  op := TensorProduct.map a.op b.op

theorem Block.tr_tensor (a b : Block) : (a.tensor b).tr = a.tr * b.tr :=
  LinearMap.trace_tensorProduct' a.op b.op

variable {J : Type} [Fintype J]

structure BlocksAt (E : Block) (M : J → Block) where
  put : ∀ j, (M j).space →ₗ[ℂ] E.space
  get : ∀ j, E.space →ₗ[ℂ] (M j).space
  cover : ∑ j, (put j).comp (get j) = LinearMap.id
  diagonal : ∀ j, ((get j).comp E.op).comp (put j) = (M j).op

theorem BlocksAt.trace {E : Block} {M : J → Block} (b : BlocksAt E M) :
    E.tr = ∑ j, (M j).tr := by
  have eq : (∑ j, (b.put j).comp ((b.get j).comp E.op)) = E.op := by
    ext x
    have h := LinearMap.congr_fun b.cover (E.op x)
    simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply] using h
  unfold Block.tr
  conv_lhs => rw [← eq,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← b.diagonal]
  exact LinearMap.trace_comp_comm' ((b.get j).comp E.op) (b.put j)

#print axioms Block.tr_tensor
#print axioms BlocksAt.trace
end MonsterRoute.Three
