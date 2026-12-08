import ResolveColumn

/-! The full joint identity on column zero follows by transport
from the destination VOA. This includes arbitrary moving inputs. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open Fractional.Recovery
variable {e : ExtendsFixed g W} {j : Fin n}
namespace ReturnGrid
variable (T : ReturnGrid e n)

theorem first_product (v : B) (q : ℤ) (w : B) :
    T.first.field v q (T.resolve w) = T.resolve (padded W n v q w) := by
  rw [← T.total w,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  have hw := avg_mem T.period (T.nz k) (T.root_eq k) w
  funext i
  rw [Column.field_apply,sum_eq_single k]
  · exact T.first_single i k hw v q
  · intro l _ ne
    rw [T.resolve_other ne hw,map_zero]
  · simp

theorem first_jacobi : T.first.JointJacobi := by
  intro l u hu v x p k m ok
  obtain ⟨w,rfl⟩ := T.resolve_surjective x
  have eq := (zeroTwist T.z T.pos).jacobi l u hu v w p k m ok
  have pass {I : Type} (f : I → B) :
      T.resolve (∑ᶠ i, f i) = ∑ᶠ i, T.resolve (f i) :=
    T.resolve.toAddMonoidHom.map_finsum_of_injective T.resolve_injective f
  have h := congrArg T.resolve eq
  rw [pass,pass] at h
  simp only [map_smul,map_sub] at h
  simp only [T.first_product]
  exact h

def firstModule : TwistedModule (T.z^0) n (T.space ⟨0,T.pos⟩) :=
  T.first.asTwist T.first_jacobi

#print axioms first_product
#print axioms firstModule
end ReturnGrid
end MonsterRoute.PowerSectors.Desc
end
