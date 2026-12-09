import MirrorEMS
import ColumnFactor

/-! Tensor the two abelian cocycles, then restrict to the actual
line and its translate. The quadratic traces give both isotropy
and trivial monodromy with the whole coset. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Phases
open Gluing
set_option maxHeartbeats 600000
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def tensor (P : Cocycle G Phase) (Q : Cocycle H Phase) : Cocycle (G × H) Phase where
  F x y z := P.F x.1 y.1 z.1 + Q.F x.2 y.2 z.2
  O x y := P.O x.1 y.1 + Q.O x.2 y.2
  first := by simp [P.first,Q.first]
  middle := by simp [P.middle,Q.middle]
  last := by simp [P.last,Q.last]
  unit := by simp [P.unit,Q.unit]
  pent := by
    intro x y z w
    simp only [Prod.fst_add,Prod.snd_add]
    linear_combination (norm := abel) P.pent x.1 y.1 z.1 w.1 + Q.pent x.2 y.2 z.2 w.2
  right := by
    intro x y z
    simp only [Prod.fst_add,Prod.snd_add]
    linear_combination (norm := abel) P.right x.1 y.1 z.1 + Q.right x.2 y.2 z.2
  left := by
    intro x y z
    simp only [Prod.fst_add,Prod.snd_add]
    linear_combination (norm := abel) P.left x.1 y.1 z.1 + Q.left x.2 y.2 z.2

/-- Polarization as in AxisLocality. -/
theorem polar (P : Cocycle G Phase) (x y : G) :
    P.O (x+y) (x+y) = P.O x x + P.O y y + (P.O x y + P.O y x) := by
  rw [P.left,P.right,P.right]
  have h := P.pent x y x y
  rw [add_comm y x] at h
  linear_combination (norm := abel) -h

variable {n : ℕ} [NeZero n] (T : Cocycle (Triple n) Phase)
abbrev line (i : ZMod n) := (labelsAt n 0).point i
abbrev coset (i : ZMod n) := (labelsAt n 1).point i

theorem zero : line (0:ZMod n) = 0 := by
  rw [line,labelsAt_point]
  simp [tag]

theorem move (i j : ZMod n) : line i + coset j = coset (i+j) := by
  unfold line coset
  rw [labelsAt_translate j,labelsAt_translate (i+j),labelsAt_add]
  abel

def restrict : Cocycle (ZMod n) Phase where
  F i j k := T.F (line i) (line j) (line k)
  O i j := T.O (line i) (line j)
  first := by intro i j;rw [zero,T.first]
  middle := by intro i j;rw [zero,T.middle]
  last := by intro i j;rw [zero,T.last]
  unit := by intro i;rw [zero,T.unit]
  pent := by
    intro i j k l
    simp only [line,labelsAt_add]
    exact T.pent _ _ _ _
  right := by
    intro i j k
    simp only [line,labelsAt_add]
    exact T.right _ _ _
  left := by
    intro i j k
    simp only [line,labelsAt_add]
    exact T.left _ _ _

def column : Fractional.Column.Extension (restrict T) where
  F i j k := T.F (line i) (line j) (coset k)
  zero := by intro i j;rw [zero,T.first]
  pent := by
    intro i j k l
    have e := T.pent (line i) (line j) (line k) (coset l)
    rw [move,show line i + line j = line (i+j) from (labelsAt_add i j).symm,
      show line j + line k = line (j+k) from (labelsAt_add j k).symm] at e
    exact e

variable (P : Cocycle (ZMod n × ZMod n) Phase) (Q : Cocycle (ZMod (2*n)) Phase)

/-- The usual choices of c are ±2πi. Only equality with the same
convention in both factors is needed. -/
structure Trace (c : ℂ) : Prop where
  base : ∀ i j : ℤ, scalar (P.O ((i:ZMod n),(j:ZMod n)) ((i:ZMod n),(j:ZMod n))) =
    Complex.exp ((i:ℂ)*j/n*c)
  lattice : ∀ p : ℤ, scalar (Q.O (p:ZMod (2*n)) (p:ZMod (2*n))) =
    Complex.exp ((p:ℂ)^2/(4*n)*c)

variable {P Q} {c : ℂ}
theorem trace (h : Trace P Q c) (t : ℤ) (j : ZMod n) :
    scalar ((tensor P Q).O ((labelsAt n t).point j) ((labelsAt n t).point j)) =
      Complex.exp ((t:ℂ)^2/(4*n)*c) := by
  rw [labelsAt_point]
  simp only [tensor,tag,scalar_add]
  rw [← Int.cast_add,← Int.cast_neg,h.base,h.lattice,← Complex.exp_add]
  congr 1
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

theorem isotropic (h : Trace P Q c) (i : ZMod n) : (restrict (tensor P Q)).O i i = 0 := by
  change ((tensor P Q).O (line i) (line i)).toMul = (1:ℂˣ)
  exact Units.ext (by simpa [line,scalar] using trace h 0 i)

theorem orthogonal (h : Trace P Q c) (i j : ZMod n) :
    (tensor P Q).O (line i) (coset j) + (tensor P Q).O (coset j) (line i) = 0 := by
  have e : (tensor P Q).O (coset (i+j)) (coset (i+j)) = (tensor P Q).O (coset j) (coset j) := by
    change ((tensor P Q).O _ _).toMul = ((tensor P Q).O _ _).toMul
    exact Units.ext ((trace h 1 _).trans (trace h 1 _).symm)
  have z : (tensor P Q).O (line i) (line i) = 0 := isotropic h i
  rw [← move,polar,z,zero_add] at e
  exact add_eq_left.mp e

theorem normalize (h : Trace P Q c) : Nonempty (restrict (tensor P Q)).Solution :=
  (restrict (tensor P Q)).normalize (cyclePeriods (NeZero.pos n)) (isotropic h)

#print axioms column
#print axioms orthogonal
#print axioms normalize
end MonsterRoute.Reflection.Single.Phases
end
