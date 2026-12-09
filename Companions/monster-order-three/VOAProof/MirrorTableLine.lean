import MirrorTableCross
import MirrorConstruction

/-! The two separate families of comparisons give all three expansions
for the actual integral fields, including the action on the second list. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Channels Crossing Canonical.Subdivision Gluing Analytic
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}
    {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    (D : Packet (family (U := U) L 0) A) (R : Packet (family (U := U) L 1) M)

structure Tables (L : Label n → LWModule U.V) where
  F : Table (U := U) L 0
  G : Table (U := U) L 1
  P : Cocycle (Label n) Phase
  Q : Cocycle (ZMod (2*n)) Phase
  trace : ∃ c, Phases.Trace P Q c
  even : Agreements F F P Q
  odd : Agreements F G P Q

namespace Tables
variable (B : Tables (U := U) L) (c : C2Cofinite U.V) (d : C2Cofinite (rankOne n))
    (grid : SplitFusion (U := U) L)

def line : Analytic.Line n A where
  P := B.P
  Q := B.Q
  trace := B.trace
  blocks := blocks D
  Y := fields D D (listFields B.F)
  cut := cut D D (listFields B.F)
  shifts := shifts D D (listFields B.F)
  compare := fun i j k _ _ _ a b f => duality D D B.F B.F c d grid B.even i j k
    ((in_range D).mp a) ((in_range D).mp b) ((in_range D).mp f)

def moduleAction (C : Conformal (line D B c d grid).fields)
    (v : ∀ k, action D R (listFields B.G) C.vac k = if k = -1 then 1 else 0) :
    (line D B c d grid).Action C M where
  blocks := blocks R
  Y := action D R (listFields B.G)
  cut := cut D R (listFields B.G)
  shifts := fun {i j u x} a b k => shifts D R (listFields B.G) i j u x a b (-k-1)
  compare := fun i j k _ _ _ a b f => duality D R B.F B.G c d grid B.odd i j k
    ((in_range D).mp a) ((in_range D).mp b) ((in_range R).mp f)
  vacuum := v

#print axioms line
#print axioms moduleAction
end Tables
end MonsterRoute.Reflection.Single.Series
end
