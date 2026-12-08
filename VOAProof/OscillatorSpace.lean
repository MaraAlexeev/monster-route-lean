import TwoOscillators
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.LinearCombination

/-! The joint highest space at a given pair of charges is precisely
the chosen coefficient space at that lattice point. -/
noncomputable section
namespace MonsterRoute.Oscillators
open Module DirectSum
set_option maxHeartbeats 1800000
variable (E : ℤ × ℤ → Type) [∀ d, AddCommGroup (E d)] [∀ d, Module ℂ (E d)]

abbrev Ambient := ⨁ d, Space (E d)

def put (d : ℤ × ℤ) : E d →ₗ[ℂ] Ambient E :=
  (lof ℂ _ (fun j => Space (E j)) d).comp ground

theorem at_put (d) (x : E d) : put E d x d = ground x :=
  DirectSum.lof_apply ℂ d _

theorem off_put {d t} (h : d ≠ t) (x : E d) : put E d x t = 0 := by
  change component ℂ _ (fun j => Space (E j)) t (lof ℂ _ _ d (ground x)) = 0
  rw [component.of,dite_eq_right h]

theorem ground_at (d) (x : E d) : put E d x d 0 = x := by
  rw [at_put]
  simp [ground]

theorem put_injective (d) : Function.Injective (put E d) := by
  intro x y h
  rw [← ground_at E d x,h,ground_at]

def diagonal (p : ℤ × ℤ → ℂ) : End ℂ (Ambient E) :=
  DirectSum.lmap (fun d => p d • (LinearMap.id : End ℂ (Space (E d))))

def up (i : Letter) : End ℂ (Ambient E) := DirectSum.lmap (fun _ => create i)
def down (i : Letter) : End ℂ (Ambient E) := DirectSum.lmap (fun _ => erase i)

def charge (m : ℂ) (c : Bool) (d : ℤ × ℤ) : ℂ :=
  if c then m * ((d.1:ℂ)+d.2) else (d.1:ℂ)-d.2

theorem charges_injective {m : ℂ} (nz : m ≠ 0) {d t : ℤ × ℤ}
    (h : ∀ c, charge m c d = charge m c t) : d = t := by
  have a : (d.1:ℂ)-d.2 = (t.1:ℂ)-t.2 := h false
  have b : (d.1:ℂ)+d.2 = (t.1:ℂ)+t.2 := mul_left_cancel₀ nz (h true)
  apply Prod.ext
  · exact_mod_cast (show (d.1:ℂ) = t.1 by linear_combination (a+b)/2)
  exact_mod_cast (show (d.2:ℂ) = t.2 by linear_combination (b-a)/2)

def Peak (m : ℂ) (d : ℤ × ℤ) (v : Ambient E) : Prop :=
  (∀ c, diagonal E (charge m c) v = charge m c d • v) ∧ ∀ i, down E i v = 0

theorem put_peak (m : ℂ) (d) (x : E d) : Peak E m d (put E d x) := by
  constructor
  · intro c
    apply DFinsupp.ext
    intro t
    change charge m c t • put E d x t = charge m c d • put E d x t
    by_cases h : d = t
    · subst t;rfl
    rw [off_put E h,smul_zero,smul_zero]
  intro i
  apply DFinsupp.ext
  intro t
  change erase i (put E d x t) = 0
  by_cases h : d = t
  · subst t
    rw [at_put]
    exact (highest (ground x)).mpr (by simp [ground]) i
  rw [off_put E h,map_zero]

theorem peak_exact {m : ℂ} (nz : m ≠ 0) (d) (v : Ambient E) :
    Peak E m d v ↔ v ∈ LinearMap.range (put E d) := by
  refine ⟨fun h => ⟨v d 0,?_⟩,?_⟩
  · apply DFinsupp.ext
    intro t
    by_cases e : d = t
    · subst t
      rw [at_put]
      exact ((highest (v d)).mp (fun i => congrArg (fun u : Ambient E => u d) (h.2 i))).symm
    rw [off_put E e]
    symm
    by_contra ne
    apply e
    apply charges_injective nz
    intro c
    exact smul_left_injective ℂ ne
      (show charge m c d • v t = charge m c t • v t from
        congrArg (fun u : Ambient E => u t) (h.1 c).symm)
  rintro ⟨x,rfl⟩
  exact put_peak E m d x

#print axioms put_injective
#print axioms peak_exact
end MonsterRoute.Oscillators
end
