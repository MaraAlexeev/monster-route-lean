import ChargeCharacters
import SeparateFamilies
import FiniteTargets

/-! Compare two twists after allowing diagonal changes of coordinates.
On nontrivial charge classes the sum over all changes is zero. -/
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

open DoubleCover

def turnMap (χ : Characters g) : Inclusion leechVOA leechVOA :=
  let u := rotation χ
  ⟨u.toLinearEquiv.toLinearMap,u.toLinearEquiv.injective,⟨u.map_vacuum,u.map_smul'⟩,u.map_omega⟩

theorem turn_comm (χ : Characters g) (x) : g ((turnMap χ).f x) = (turnMap χ).f (g x) :=
  rotation_comm χ x

def rotated (s : Sample g N) (χ : Characters g) : Sample g N where
  carrier := s.carrier
  twist := pull (turnMap χ) (turn_comm χ) s.twist
  simple := by
    intro S closed
    apply s.simple
    intro u k x hx
    obtain ⟨v,rfl⟩ := (rotation χ).toLinearEquiv.surjective u
    exact closed v k x hx
  w := s.w
  low := s.low
  x := s.x
  mem := s.mem
  ne := s.ne

def family (s : Bool → Sample g N) (i : Bool × Characters g) := rotated (s i.1) i.2

local notation "word" => wordStateLatGen leech
variable [Finite (Coin g)] (s : Bool → Sample g N)
local notation "F" => family s

theorem cancel_charge (b : Bool) (a : Λ) (ne : residue g a ≠ 0) (l : List Twist.Letter) (k : ℤ) :
    ∑ χ : Characters g, read F (op F (word l a) k (tuple F)) (b,χ) = 0 := by
  have h (χ : Characters g) :
      read F (op F (word l a) k (tuple F)) (b,χ) =
        χ (residue g a) * (s b).read ((s b).twist.YM (word l a) k (s b).x) := by
    change (s b).read ((s b).twist.YM (rotation χ (word l a)) k (s b).x) = _
    rw [rotation_word,map_smul]
    simp
  simp_rw [h]
  rw [← Finset.sum_mul,AddChar.sum_apply_eq_zero_iff_ne_zero.mpr ne,zero_mul]

def total (b : Bool) : Tuple F →ₗ[ℂ] ℂ :=
  ∑ χ : Characters g, (LinearMap.proj (b,χ)).comp (read F)

theorem total_apply (b : Bool) (x : Tuple F) :
    total s b x = ∑ χ : Characters g, read F x (b,χ) := by
  simp [total,LinearMap.sum_apply]

theorem balanced (pos : 0 < N) (per : g^N = 1) (free : FreeCurrents g) :
    span F (tuple F) ≤ LinearMap.ker (total s true - total s false) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,rfl⟩
  let S := (LinearMap.ker (total s true - total s false)).comap (stateMap F k (tuple F))
  suffices e : S = ⊤ from (show u ∈ S from e.symm ▸ Submodule.mem_top)
  rw [eq_top_iff,← wordStateLatGen_span,Submodule.span_le]
  rintro _ ⟨⟨l,a⟩,rfl⟩
  change op F (word l a) k (tuple F) ∈ LinearMap.ker _
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,total_apply,total_apply]
  by_cases zero : residue g a = 0
  · obtain ⟨c,eq⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (difference g))).mp zero
    change Lifts.image g c - c = a at eq
    obtain ⟨z,h⟩ := Submodule.mem_span_singleton.mp (invariant_word F pos per free c l k)
    rw [eq] at h
    simp [← h]
  rw [cancel_charge s true a zero,cancel_charge s false a zero]

#print axioms balanced
end MonsterRoute.Fractional
