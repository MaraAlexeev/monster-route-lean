import InvariantWords
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! A finite group of diagonal symmetries commuting with a Leech turn.
Its characters will let us pick out exactly the charges in (g − 1)Λ. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical VOA.LatGen VOA.Moonshine
open VOA.IntegralLattice HeisenbergN
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "V" => leechVOA
local notation "L" => leech
local notation "E" => latChargeGen leech
local notation "Λ" => leech.carrier
local notation "wt" => VOA.LatGen.halfNorm leech
local notation "bigr" => bigradα leech
variable {g : Aut leechVOA} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

def difference (g : Aut leechVOA) := (Lifts.action g).toLinearMap - LinearMap.id

abbrev Coin (g : Aut leechVOA) := Λ ⧸ LinearMap.range (difference g)

theorem coin_finite (free : Lifts.Free g) : Finite (Coin g) := by
  have inj : Function.Injective (difference g) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a h
    exact free a (sub_eq_zero.mp h)
  apply Nat.finite_of_card_ne_zero
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (difference g) inj)]
  change Int.natAbs (LinearMap.det (difference g)) ≠ 0
  exact Int.natAbs_ne_zero.mpr (fun e => LinearMap.det_eq_zero_iff_ker_ne_bot.mp e
    (LinearMap.ker_eq_bot.mpr inj))

abbrev Characters (g : Aut leechVOA) := AddChar (Coin g) ℂ
def residue (g : Aut leechVOA) := (LinearMap.range (difference g)).mkQ

def diagonal (χ : Characters g) : Λ →+ Additive ℂˣ where
  toFun a := Additive.ofMul ⟨χ (residue g a), χ (-residue g a),
    by rw [← χ.map_add_eq_mul,add_neg_cancel,χ.map_zero_eq_one],
    by rw [← χ.map_add_eq_mul,neg_add_cancel,χ.map_zero_eq_one]⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    change χ (residue g 0) = 1
    rw [map_zero,χ.map_zero_eq_one]
  map_add' a b := by
    apply Additive.toMul.injective
    apply Units.ext
    change χ (residue g (a+b)) = χ (residue g a) * χ (residue g b)
    rw [map_add,χ.map_add_eq_mul]

def rotation (χ : Characters g) : Aut leechVOA :=
  charAut L (diagonal χ) leech_even leech_posDef

theorem rotation_word (χ : Characters g) l a :
    rotation χ (wordStateLatGen L l a) = χ (residue g a) • wordStateLatGen L l a := by
  rw [wordStateLatGen_eq]
  exact charLat_latStateGen L (diagonal χ) leech_posDef (wordStateN l) a

theorem rotation_comm (χ : Characters g) (x) : g (rotation χ x) = rotation χ (g x) := by
  have eq : g * rotation χ = rotation χ * g := by
    apply Lifts.determines
    intro a
    have d (b) : rotation χ (E b) = χ (residue g b) • E b :=
      charLat_latStateGen L (diagonal χ) leech_posDef _ _
    have p : residue g (Lifts.image g a) = residue g a := by
      rw [← sub_eq_zero,← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩
    rw [Aut.mul_apply,Aut.mul_apply,d,Lifts.on_exp,map_smul,map_smul,d,Lifts.on_exp,p,smul_comm]
  exact congrArg (fun u : Aut leechVOA => u x) eq

#print axioms coin_finite
#print axioms rotation_comm
end MonsterRoute.Fractional
