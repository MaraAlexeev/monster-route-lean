import CartanConjugacy
import StartSemisimple

/-! The Cartan used here is intrinsic to a candidate first move. In
particular every root of the transported Cartan is nonzero on some
fixed current. -/
namespace MonsterRoute.Periodic
open VOA VOA.Moonshine LieAlgebra
set_option synthInstance.maxSize 4096

theorem current_cartan {g : Aut (start 3)} (pos : 0 < orderOf g)
    (e : ExtendsFixed g leechVOA) :
    (fixedCentralizer (currentAction g)).IsCartanSubalgebra := by
  let := (start 3).finrank 1
  let := triple_ss
  apply stable_cartan (currentAction g) pos _ (fixed_comm e)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [current_power,pow_orderOf_eq_one]
  rfl

theorem current_coordinates {g : Aut (start 3)} (pos : 0 < orderOf g)
    (e : ExtendsFixed g leechVOA) (H : LieSubalgebra ℂ Curr) [H.IsCartanSubalgebra] :
    ∃ p : Curr ≃ₗ⁅ℂ⁆ Curr, (∀ x, p x ∈ fixedCentralizer (currentAction g) ↔ x ∈ H) ∧
      ∀ x ∈ H, p.symm (currentAction g (p x)) ∈ H := by
  let := (start 3).finrank 1
  let := triple_ss
  let := current_cartan pos e
  obtain ⟨p,h⟩ := cartan_conjugacy H (fixedCentralizer (currentAction g))
  refine ⟨p,h,fun x hx => (h _).mp ?_⟩
  rw [p.apply_symm_apply]
  exact stable _ ((h x).mpr hx)

#print axioms current_cartan
#print axioms current_coordinates
#check current_coordinates
end MonsterRoute.Periodic
