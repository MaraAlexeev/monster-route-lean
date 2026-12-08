import Powers
import VOA.Examples.LatticeGenInstance

noncomputable section
namespace MonsterRoute
open VOA VOA.CartanLattices VOA.LatGen

/-- Model the start directly by the lattice VOA of the orthogonal sum. -/
def start (m : ℕ) := latticeVOAGen (copies e8 m) (copies_even e8_even m) (copies_pos e8_posDef m)

theorem charge_start (m : ℕ) : (start m).centralCharge = ((8*m : ℕ) : ℂ) := by
  rw [start, latticeVOAGen_centralCharge, e8_power_rank]

#print axioms charge_start
end MonsterRoute
