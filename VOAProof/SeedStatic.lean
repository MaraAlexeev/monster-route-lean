import StaticPlus
import OldEmbedding

/-! The entire static test lives on the old weak module. Its data
and the neutral embedding are independent of the moving operator. -/
noncomputable section
namespace MonsterRoute.Canonical.Quartic
open VOA VOA.Moonshine AutMonster Products Fractional Fractional.Column Lifts Module
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {n : ℕ} [NeZero n]
    {U : Set (FormalDist (End ℂ A))} {C : Seeds.Stress U vac T}
    {g h : Aut leechVOA} {Y : Obj} {e : ExtendsFixed g Y.V}
    {D : Seeds.Rows C (2*n)} {E : Seeds.Old C (fixedTheory (g*h))}

/-- The old row projection, one even sample and the vacuum
coefficient. Nothing in this input depends on a moving operator. -/
structure Reading (g h : Aut leechVOA) (D : Seeds.Rows C (2*n))
    (E : Seeds.Old C (fixedTheory (g*h))) where
  base : E.Base D
  original : Sample g n
  even : A →ₗ[ℂ] original.carrier
  action : ∀ u i x, even (E.M.act u i x) = original.twist.YM u.val ((n:ℤ)*i) (even x)
  live : ∃ x, D.p ((n+1:ℕ) : ZMod (2*n)) x = x ∧ even x ≠ 0
  value : Dual ℂ A
  unit : value vac = 1
  off : ∀ d : ℤ, 0 ≠ d → ∀ x ∈ C.grade d, value x = 0

namespace Reading
variable (B : Reading g h D E) (R : Seeds.Adjacent D)

def data : Static.Data A (orbifold (Subgroup.zpowers (g*h))).carrier where
  grade := C.grade
  turn := ∑ i : ZMod (2*n), Fractional.root (2*n) ^ i.val • D.p i
  down := C.L 1
  up := C.L (-1)
  old := E.M.YM
  vac := B.value

def inclusion : ExtendsFixed (g*h) R.algebra where
  f := E.j
  inj := Function.LeftInverse.injective E.left
  hom := ⟨E.unit_j,fun u k v => by
    rw [B.base.action,PreVertexAlgebra.smul_def,B.base.all_old R];rfl⟩
  conformal := by
    change E.M.YM (fixedTheory (g*h)).conformalVector 0 vac = C.w 0 vac
    rw [E.w]

include B in
theorem range (x) : D.p 0 x = x ↔ x ∈ LinearMap.range E.j := by
  constructor
  · exact fun h => ⟨_,B.base.right x h⟩
  · rintro ⟨u,rfl⟩
    exact B.base.inside u

def placement : Placement g h R.cycle R.stress :=
  place R (B.inclusion R) B.range B.original B.even
    (fun u i x => by
      change B.even (mode (R.algebra.Y (E.j u)) i x) = _
      rw [B.base.all_old R]
      exact B.action u i x) B.live

theorem fixed_j (w) : (B.placement R).z (E.j w) = E.j w :=
  ((B.placement R).copy.range _).mpr ⟨w,rfl⟩

theorem realized : B.data.Realized (B.placement R).z E.j where
  grade := rfl
  turn := fun _ => rfl
  down := by
    change mode C.w 2 = mode (R.cycle.system.Y (R.stress.w 0 vac)) 2
    rw [R.cycle.system.stress R.stress]
    rfl
  up := by
    change mode C.w 0 = mode (R.cycle.system.Y (R.stress.w 0 vac)) 0
    rw [R.cycle.system.stress R.stress]
    rfl
  old := fun u => (B.base.all_old R u).symm
  covers := fun x h => ((B.placement R).copy.range x).mp h
  unit := B.unit
  off := B.off

theorem exact_test (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    B.data.Test ↔ Good (pack R.algebra) :=
  (B.placement R).static_iff (B.realized R) (B.fixed_j R)
    ((B.placement R).prepare hy cy quiet odd comm oh neg).1

theorem compare (test : B.data.Test) (last : (B.placement R).Back ∨ PlusTest)
    (hy : Good Y) (cy : Cyclic n e) (quiet : Y.quiet) (odd : Odd n)
    (comm : Commute g h) (oh : orderOf h = 2) (neg : ∀ x ∈ leechVOA.grading 1, h x = -x) :
    point Y = moonPoint :=
  (B.placement R).compare_either (B.realized R) test last hy cy quiet odd comm oh neg

#print axioms exact_test
#print axioms compare
end Reading
end MonsterRoute.Canonical.Quartic
