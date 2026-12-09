import MirrorTableLine
import MirrorTableReturns
import MirrorTableState

/-! A factorwise alternative to the cyclic extension input.
No tensor fields, tensor Jacobi identities or extension objects occur
in the premises. The two ordinary scalar comparisons remain inputs
for the base and for the lattice separately. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Module Canonical.Subdivision Gluing Analytic
open VOA.Classification.COne VOA.Classification.COne.LatMod VOA.LatGen.Triplet
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 14000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

/-- The only normalizations concern ordinary arrows with one neutral
input. Nonzero arrows are needed in the opposite positions. -/
structure Factors (L : Label n → LWModule U.V) extends Tables (U := U) L where
  units : UnitsAt (U := U) L
  acting : Neutral F units
  receiving : Neutral G units
  right : RightUnit F units
  live : Opposites F

namespace Factors
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    (D : Packet (family (U := U) L 0) A)
    (B : Factors (U := U) L) (su : StronglyRational U.V) (grid : SplitFusion (U := U) L)

theorem lattice_c2 (n : ℕ) [NeZero n] : C2Cofinite (rankOne n) :=
  (V2m_stronglyRational n (NeZero.pos n)).c2Cofinite

def tensorLine : Analytic.Line.TensorLine (U := U)
    (Tables.line D B.toTables su.c2Cofinite (lattice_c2 n) grid) L where
  f := fixedMap D B.units
  g := latticeMap D B.units
  fixed := fun u => (in_range D).mpr ⟨_,rfl⟩
  lattice := fun b => (in_range D).mpr ⟨_,rfl⟩
  states := D
  sector := fun _ _ => rfl
  even := restrictions D D B.F B.units B.acting
  returns := returns D B.F B.live
  v := vacuum D B.units
  zero := (in_range D).mpr ⟨_,rfl⟩
  unit := by
    apply FormalDist.ext
    intro k
    have a := vacuum_modes D D B.F B.units B.acting (-k-1)
    rw [← mode_one] at a
    change power D D (listFields B.F) (-(-k-1)-1) _ = (1 : FormalDist (End ℂ A)) (-(-k-1)-1) at a
    rw [show -(-k-1)-1=k by omega] at a
    exact a
  create := by
    intro x
    obtain ⟨a,b⟩ := creates D B.F B.units B.right x
    exact ⟨a,fun k h => b (-k-1) (by omega)⟩
  translate := translates D B.F B.units B.acting

variable {S : AddSubgroup (Label n)} (copy : Canonical.Subdivision.Copy U X L S)
    (s : Grades.Spectrum (U := U) (block (U := U) L 0))

include copy s B su grid in
theorem one_coset : OneCoset (U := U) L := by
  let E := packet (family (U := U) L 0)
  let R := packet (family (U := U) L 1)
  let C := tensorLine E B su grid
  let Y := Tables.moduleAction E R B.toTables su.c2Cofinite (lattice_c2 n) grid (C.state copy s)
    (vacuum_modes E R B.G B.units B.receiving)
  exact C.one_coset copy s Y R (restrictions E R B.G B.units B.receiving) su grid

include copy s B su grid in
theorem mirror (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) :
    Mirror U L :=
  single_mirror grid (one_coset B su grid copy s) quiet weight

#print axioms one_coset
#print axioms mirror
end Factors
end MonsterRoute.Reflection.Single.Series
end
