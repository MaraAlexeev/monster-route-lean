import SectorClosure
import SectorExponentials

/-! No independent gluing or classification assumption is needed
for the order-thirty move. The same twisted identity that certifies
the fields proves that the explicit transfer respects every mode. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open Canonical

theorem gluing {i : ℕ} (le : i ≤ 30)
    (jac : TwistedJacobi (principalShift ^ i) 30 (Li.fields (30-i))) :
    Li.Gluing i :=
  gluing_of_matches le (all_matches jac (exponentials le))

theorem sectors_of_jacobi
    (jac : ∀ i : ℕ, 0 < i → i < 30 →
      TwistedJacobi (principalShift ^ i) 30 (Li.fields (30-i))) : ShiftSectors :=
  Li.sectors jac (fun i pos lt => gluing lt.le (jac i pos lt))

#print axioms gluing
#print axioms sectors_of_jacobi
#check sectors_of_jacobi
end MonsterRoute.Neighbour
