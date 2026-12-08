import ShiftEnergy
import ShiftSupport

/-! The two identities still needed for the order-thirty construction are
the twisted Jacobi identity and the compatibility of the Leech gluing maps.
The fields, grading, irreducibility and shifted current are explicit. -/
noncomputable section
namespace MonsterRoute.Neighbour.Li
open VOA VOA.LatGen VOA.CartanLattices Module Canonical
local notation "V" => start 3

open VOA.Moonshine

theorem diagonal_action (j : ℕ) (p : Index) (nn : 0 ≤ p.1) (x : FockSpace)
    (hx : x ∈ bigradα triple p) :
    fields j (V).conformalVector 30 x = energy j p • x := by
  have g : x ∈ (V).grading (p.1 + halfNorm triple p.2) :=
    bigradα_le_gradingLatGen triple p.1 p.2 hx
  have h : (V).smul H 0 x = (F diagonal p.2 : ℂ) • x := by
    obtain ⟨q,_,rfl⟩ := hx
    rw [mkEα_apply]
    exact smul_hSt_zero_latStateGen triple (copies_even e8_even 3)
      (copies_pos e8_posDef 3) diagonal q p.2
  rw [conformal,(V).L_zero_grading x g,h,smul_smul,← add_smul,← add_smul]
  congr 1
  unfold energy ticks
  rw [Int.toNat_of_nonneg nn]
  change ((p.1 + F p.2 p.2 / 2 : ℤ) : ℂ) + _ + _ = _
  push_cast
  ring

theorem shifted_zero (j : ℕ) (x : triple.carrier) (v : FockSpace) :
    coordEα triple x (fields j H 0 v) =
      ((F diagonal x : ℂ) + 62*j) • coordEα triple x v := by
  rw [current,map_add,map_smul,add_smul]
  exact congrArg (· + _) (coordEα_smul_hSt_zero triple (copies_even e8_even 3)
    (copies_pos e8_posDef 3) diagonal x v)

theorem laws {i : ℕ} (lt : i < 30)
    (jac : TwistedJacobi (principalShift ^ i) 30 (fields (30-i))) :
    Laws i (fields (30-i)) :=
  ⟨vacuum _,truncation _,support lt.le,jac,diagonal_action _,triangular _⟩

def Gluing (i : ℕ) : Prop :=
  ∃ p : LatModuleGen leech →ₗ[ℂ] FockSpace,
    (∀ u j x, p (leechVOA.smul (shiftEmbedding.f u) j x) =
      fields (30-i) u.val (30*j) (p x)) ∧
    (∀ x, p (leechDual x) = ((zeta : ℂ)⁻¹)^i • p x) ∧
    (∀ x, leechDual x = ((zeta : ℂ)⁻¹)^i • x → p x = 0 → x = 0) ∧
    LinearMap.range p = glued (30-i)

theorem sectors
    (jac : ∀ i : ℕ, 0 < i → i < 30 →
      TwistedJacobi (principalShift ^ i) 30 (fields (30-i)))
    (glue : ∀ i : ℕ, 0 < i → i < 30 → Gluing i) : ShiftSectors := by
  apply shift_of_fields
  intro i pos lt
  obtain ⟨p,h⟩ := glue i pos lt
  exact ⟨_,p,laws lt (jac i pos lt),⟨_,shifted_zero _⟩,h⟩

#print axioms diagonal_action
#print axioms shifted_zero
#print axioms laws
#print axioms sectors
end MonsterRoute.Neighbour.Li
