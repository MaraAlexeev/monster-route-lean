import ChangeGenerator
import SignRoute

/-! Algebraic conjugacy, also called rational conjugacy, means
conjugacy after taking a power coprime to the order. It preserves
the entire set of possible targets, even those with currents. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B} {g : Aut V}
  {n k i j : ℕ}

open Fractional

def SameTurn (g h : Aut V) : Prop :=
  ∃ k : ℕ, k.Coprime (orderOf g) ∧ ∃ u : Aut V, u * g^k = h * u

theorem SameTurn.order {h : Aut V} (t : SameTurn g h) : orderOf g = orderOf h := by
  obtain ⟨k,c,u,e⟩ := t
  exact c.symm.orderOf_pow.symm.trans (SemiconjBy.orderOf_eq u e)

theorem conjugate_construction {h u : Aut V} (eq : u * g = h * u)
    {e : ExtendsFixed g W} (cy : Cyclic n e) : ∃ a : ExtendsFixed h W, Cyclic n a := by
  let j : Inclusion V V :=
    ⟨u.toLinearEquiv.toLinearMap,u.toLinearEquiv.injective,⟨u.map_vacuum,u.map_smul'⟩,u.map_omega⟩
  exact move_forward j u.toLinearEquiv.bijective (fun x => congrArg (fun a : Aut V => a x) eq)
    ((SemiconjBy.orderOf_eq u eq).symm.trans cy.2.1) cy

theorem SameTurn.construction {h : Aut V} (t : SameTurn g h) :
    (∃ e : ExtendsFixed g W, Cyclic n e) ↔ (∃ e : ExtendsFixed h W, Cyclic n e) := by
  have ord := t.order
  obtain ⟨k,c,u,eq⟩ := t
  constructor
  · rintro ⟨e,cy⟩
    obtain ⟨_,p⟩ := change_generator (k := k) (by rwa [← cy.2.1]) cy
    exact conjugate_construction eq p
  rintro ⟨e,cy⟩
  have o := ord.trans cy.2.1
  apply (generator_iff cy.1 o (k := k) (by rwa [← o])).mpr
  have inv : u⁻¹ * h = g^k * u⁻¹ := by
    apply mul_left_cancel (a := u)
    rw [← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc,eq,mul_assoc,mul_inv_cancel,mul_one]
  exact conjugate_construction inv cy

theorem SameTurn.targets_eq {h : Aut V} (t : SameTurn g h) (n : ℕ) :
    targets g n = targets h n := by
  ext y
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => t.construction

theorem SameTurn.recognized {h : Aut V} (t : SameTurn g h) : Recognized g ↔ Recognized h := by
  unfold Recognized
  rw [t.order]
  constructor
  · intro r Y hy q e cy
    obtain ⟨_,p⟩ := t.construction.mpr ⟨e,cy⟩
    exact r Y hy q _ p
  intro r Y hy q e cy
  obtain ⟨_,p⟩ := t.construction.mp ⟨e,cy⟩
  exact r Y hy q _ p

#print axioms SameTurn.targets_eq
#print axioms SameTurn.recognized
end MonsterRoute.Canonical
