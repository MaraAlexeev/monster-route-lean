import OrdinarySum
import GluedVOA

/-! Coordinate projections for the finite sum of simple modules. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision.Boxes
open VOA VOA.VertexOperatorAlgebra Module Gluing RowSum
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Fintype G] {B : Type} [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra B} {L : G → LWModule V}

def proj (L : G → LWModule V) (i : G) : End ℂ (Space L) :=
  (put L i).comp (get L i)

omit [Fintype G] in
theorem inj (i : G) : Function.Injective (put L i) := fun x y h =>
  (RowSum.same L i x).symm.trans ((congrFun h i).trans (RowSum.same L i y))

omit [Fintype G] in
theorem proj_same (i : G) (x) : proj L i (put L i x) = put L i x :=
  congrArg (put L i) (RowSum.same L i x)

omit [Fintype G] in
theorem proj_off (i j : G) (ne : j ≠ i) (x) : proj L j (put L i x) = 0 :=
  (congrArg (put L j) (off L ne x)).trans (map_zero _)

theorem span (L : G → LWModule V) :
    (⨆ i : G, LinearMap.range (put L i)) = ⊤ := by
  apply top_unique
  intro x _
  rw [← total L x]
  refine Submodule.sum_mem _ fun i _ => (le_iSup (fun j : G => LinearMap.range (put L j)) i : LinearMap.range (put L i) ≤
    ⨆ j : G, LinearMap.range (put L j)) ?_
  exact ⟨_,rfl⟩

theorem on_sum {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : Space L →ₗ[ℂ] M) (x : Space L) :
    f x = ∑ i, f (put L i (x i)) := by rw [← map_sum,total]

#print axioms span
end MonsterRoute.Canonical.Subdivision.Boxes
