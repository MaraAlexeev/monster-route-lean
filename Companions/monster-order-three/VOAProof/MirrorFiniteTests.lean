import MirrorGridTests

/-! A finite family of exact scalar comparisons suffices on a split grid.
Each exterior test concerns a full convergent series at one point.
There is no claim that numerical approximations certify these values. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Canonical.Subdivision Gluing
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

/-- Input type of the conclusion of Fusion.dimension_one on the grid. -/
def Dimensions (L : Label n → LWModule U.V) : Prop :=
  ∀ i j, fusionRule (L i).isMod (L j).isMod (L (i+j)).isMod = 1

omit [NeZero n] in
theorem lines_of_dimensions (dim : Dimensions (U := U) L) : Products.Frame.Lines (U := U) L := by
  intro i j a b p q
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' a p).mp (dim i j) b
  have z : c ≠ 0 := by intro e;apply q;rw [← h,e,zero_smul]
  exact ⟨Units.mk0 c z,h.symm⟩

structure FiniteTests (L : Label n → LWModule U.V) where
  F : Table (U := U) L 0
  G : Table (U := U) L 1
  units : UnitsAt (U := U) L
  acting : Neutral F units
  receiving : Neutral G units
  right : RightUnit F units
  live : Live F
  live' : Live G
  P : Cocycle (Label n) Phase
  Q : Cocycle (ZMod (2*n)) Phase
  trace : ∃ c, Phases.Trace P Q c
  swap : ExchangeTests F P Q
  even : ValueTests F F P Q
  odd : ValueTests F G P Q

namespace FiniteTests
variable (B : FiniteTests (U := U) L) (su : StronglyRational U.V)
    (grid : SplitFusion (U := U) L) (dim : Dimensions (U := U) L)

def factors : Factors (U := U) L where
  F := B.F
  G := B.G
  P := B.P
  Q := B.Q
  trace := B.trace
  even := agreements B.F B.F B.P B.Q su grid (lines_of_dimensions dim) B.live B.live B.swap B.even
  odd := agreements B.F B.G B.P B.Q su grid (lines_of_dimensions dim) B.live B.live' B.swap B.odd
  units := B.units
  acting := B.acting
  receiving := B.receiving
  right := B.right
  live := by
    intro i
    obtain ⟨a,b⟩ := B.live (-i) i 0 (neg_add_cancel i)
    exact ⟨fun e => a (Subtype.ext e),fun e => b (Subtype.ext e)⟩

variable {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (r : Residues (U := U) L) (pos : ∀ x, (L x).h.re ≤ 0 → x = 0)
include B su grid dim copy r pos

theorem one_coset : OneCoset (U := U) L :=
  Factors.ordinary r copy pos (B.factors su grid dim) su grid

theorem mirror (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) :
    Mirror U L :=
  single_mirror grid (B.one_coset su grid dim copy r pos) quiet weight

#print axioms one_coset
#print axioms mirror
end FiniteTests
end MonsterRoute.Reflection.Single.Series
end
