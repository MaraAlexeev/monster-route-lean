import Orbifolds
import PrimeGrid
import VOA.Modules.ZhuBijection

/-! Interface for the action of a single conformal automorphism of the
base on all classes in the split cyclic table. -/
namespace MonsterRoute.Canonical.Subdivision
open VOA

def Mirror {n : ℕ} (U : Obj) (L : Label n → LWModule U.V) : Prop :=
  ∃ α : Inclusion U.V U.V, Function.Surjective α.f ∧ ∀ x,
    ∃ e : (L x).carrier ≃ₗ[ℂ] (L x.swap).carrier,
      ∀ u k v, e (mode ((L x).isMod.YM u) k v) =
        mode ((L x.swap).isMod.YM (α.f u)) k (e v)

end MonsterRoute.Canonical.Subdivision
