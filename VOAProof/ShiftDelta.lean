import ShiftFields
import ConcreteLattice

/-! Coefficients of Li's shift operator. After removing the charge
power, the exponential has logarithmic derivative with coefficient
(−1)^(m+1) (j/30) H_m. The recurrence is finite in every degree. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

def coeff (j : ℕ) : ℕ → End ℂ FockSpace
  | 0 => 1
  | n+1 => ((n+1:ℂ)⁻¹) • ∑ l : Fin (n+1),
      ((-1:ℂ)^(n+2-l.val) * (j:ℂ)/30) •
        (mode ((V).Y H) ((n+1:ℕ) - (l.val:ℤ)) ∘ₗ coeff j l.val)
termination_by n => n
decreasing_by exact l.isLt

theorem lower {p : Index} {x : FockSpace} (hx : x ∈ bigradα triple p)
    (m : ℤ) (pos : 0 < m) :
    mode ((V).Y H) m x ∈ bigradα triple (p.1-m,p.2) := by
  obtain ⟨q,hq,rfl⟩ := hx
  rw [mkEα_apply]
  change (latticeVOAGen triple (copies_even e8_even 3) (copies_pos e8_posDef 3)).smul (hSt triple diagonal) m (latStateGen triple q p.2) ∈ _
  rw [lattice_nonzero_mode triple (copies_even e8_even 3) (copies_pos e8_posDef 3) _ _ _ m pos.ne']
  exact ⟨_,chargeOsc_mem_gradingZN triple diagonal m hq,rfl⟩

theorem coeff_grade (j : ℕ) {p : Index} {x : FockSpace} (hx : x ∈ bigradα triple p)
    (l : ℕ) : coeff j l x ∈ bigradα triple (p.1-l,p.2) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    cases l with
    | zero => simpa [coeff]
    | succ n =>
      rw [coeff,LinearMap.smul_apply,LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
      rw [LinearMap.smul_apply,LinearMap.comp_apply]
      apply Submodule.smul_mem
      have t := lower (ih k.val k.isLt) (((n+1:ℕ):ℤ)-k.val) (by omega)
      change _ ∈ bigradα triple (p.1-k.val-(((n+1:ℕ):ℤ)-k.val),p.2) at t
      rwa [show p.1-k.val-(((n+1:ℕ):ℤ)-k.val) = p.1-((n.succ:ℕ):ℤ) by omega] at t

theorem coeff_zero (j : ℕ) {p : Index} {x : FockSpace} (hx : x ∈ bigradα triple p)
    (l : ℕ) (lt : p.1 < l) : coeff j l x = 0 := by
  have h := coeff_grade j hx l
  rwa [bigradα_eq_bot_of_neg triple p.2 (by omega),Submodule.mem_bot] at h

#print axioms coeff_grade
end MonsterRoute.Neighbour.Li
