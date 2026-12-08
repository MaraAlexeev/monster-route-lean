import SeedSimple
import CurrentField

/-! Input to integral multiplication. The old fixed fields act on
each simple row. All new data live in the single adjacent operator
R. In particular there are no products for non-adjacent rows, no
associator, and only one quadratic operator equation. -/
noncomputable section
namespace MonsterRoute.Seeds
open VOA Module Fractional.Column
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {T : End ℂ A} {vac : A} {N : ℕ} [NeZero N]
    {U : Set (FormalDist (End ℂ A))}

structure Rows (C : Stress U vac T) (N : ℕ) [NeZero N] extends Blocks (ZMod N) A where
  size : 1 < N
  live : vac ≠ 0
  unit : toBlocks.In 0 vac
  tv : T vac = 0
  pair : ∀ a ∈ U, ∀ b ∈ U, Local a b
  field : ∀ a ∈ U, IsField a
  create : ∀ a ∈ U, ∀ q : ℤ, q < 0 → a q vac = 0
  cov : ∀ a ∈ U, Reconstruction.DCovariant T a
  neutral : ∀ a ∈ U, ∀ i x, toBlocks.In i x → ∀ k, toBlocks.In i (mode a k x)
  simple : ∀ i (P : Submodule ℂ A), (∀ a ∈ U, ∀ k x, toBlocks.In i x → x ∈ P → mode a k x ∈ P) →
    (∃ x, toBlocks.In i x ∧ x ∈ P ∧ x ≠ 0) → ∀ x, toBlocks.In i x → x ∈ P

variable {C : Stress U vac T} {D : Rows C N}

structure Adjacent (D : Rows C N) where
  R : End ℂ A
  grade : C.J R 1 = R
  shift : ∀ i x, D.toBlocks.In i x → D.toBlocks.In (i+1) (R x)
  live : ∀ i, ∃ x, D.toBlocks.In i x ∧ R x ≠ 0
  primary : ∀ k p, ⁅C.L k,C.J R p⁆ = -(p:ℂ) • C.J R (k+p)
  cross : ∀ a ∈ U, Local a (C.moving R)
  square : ⁅R,C.J R (-1)⁆ = 0

namespace Adjacent
variable (B : Adjacent D)

theorem current : Current C.L (C.J B.R) := ⟨B.primary,by rw [B.grade,B.square]⟩

theorem moves (i x) (h : D.toBlocks.In i x) (m : ℤ) : D.toBlocks.In (i+1) (C.J B.R m x) := by
  rw [Stress.J,LieRing.of_associative_ring_bracket,LinearMap.neg_apply,LinearMap.sub_apply,
    End.mul_apply,End.mul_apply]
  exact (row D.toBlocks (i+1)).neg_mem ((row D.toBlocks (i+1)).sub_mem
    (D.neutral C.w C.supplied _ _ (B.shift i x h) m)
    (B.shift i _ (D.neutral C.w C.supplied i x h m)))

theorem zero : C.J B.R 0 vac = 0 := by
  have m := C.lower B.R B.current 0 0 vac (by rw [C.lowest];exact Submodule.mem_span_singleton_self _)
  rw [sub_self,C.lowest] at m
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp m
  have t := B.moves _ _ D.unit 0
  rw [zero_add] at t
  have nz : (1 : ZMod N) ≠ 0 := by
    intro z
    have h := congrArg ZMod.val z
    rw [ZMod.val_one_eq_one_mod,ZMod.val_zero,Nat.mod_eq_of_lt D.size] at h
    omega
  have q := D.other 1 0 nz vac
  rw [D.unit] at q
  rw [← t,← e,map_smul,q,smul_zero]

def cycle : Cycle U (C.moving B.R) vac T N where
  toBlocks := D.toBlocks
  identity := by obtain ⟨a,m,e,_⟩ := C.unit;exact ⟨a,m,e⟩
  live := D.live
  unit := D.unit
  tv := D.tv
  pair := D.pair
  cross := B.cross
  commute := fun _ _ => B.current.commute _ _
  field := by rintro a (rfl|m);exact C.trunc B.R B.current;exact D.field a m
  create := by rintro a (rfl|m);exact C.create B.R B.current B.zero;exact D.create a m
  cov := by rintro a (rfl|m);exact C.cov B.R B.current;exact D.cov a m
  neutral := D.neutral
  move := by intro i x h k;rw [C.mode_moving];exact B.moves i x h k
  jump := by
    intro i
    obtain ⟨x,m,n⟩ := B.live i
    exact ⟨x,m,1,by rw [C.mode_moving,B.grade];exact n⟩
  simple := D.simple

def stress : Stress (insert (C.moving B.R) U) vac T :=
  { C with
    unit := by obtain ⟨a,m,h⟩ := C.unit;exact ⟨a,Set.mem_insert_of_mem _ m,h⟩
    supplied := Set.mem_insert_of_mem _ C.supplied }

abbrev algebra := B.cycle.algebra B.stress
def line : Line B.algebra N := B.cycle.line B.stress C.supplied
theorem simple : B.algebra.IsSimple := B.cycle.isSimple B.stress C.supplied

theorem old (a) (h : a ∈ U) : B.algebra.Y (a 0 vac) = a :=
  B.cycle.system.given (B.cycle.seed a (Set.mem_insert_of_mem _ h))

theorem new_field : B.algebra.Y (C.moving B.R 0 vac) = C.moving B.R :=
  B.cycle.system.given (B.cycle.seed _ (Set.mem_insert _ _))

theorem first : B.algebra.grading 1 ≠ ⊥ ∧
    ∃ x, B.line.toBlocks.In 1 x ∧ x ∈ B.algebra.grading 1 ∧ x ≠ 0 := by
  have m := C.lower B.R B.current (-1) 0 vac (by rw [C.lowest];exact Submodule.mem_span_singleton_self _)
  have j := B.moves 0 vac D.unit (-1)
  rw [zero_add] at j
  rw [show (0:ℤ)-(-1) = 1 by decide] at m
  have n : C.J B.R (-1) vac ≠ 0 := by
    intro z
    have eq := B.new_field
    change B.algebra.Y (C.J B.R (-1) vac) = _ at eq
    rw [z,map_zero] at eq
    obtain ⟨x,_,nx⟩ := B.live 0
    apply nx
    rw [← B.grade,← C.mode_moving,← eq]
    rfl
  exact ⟨fun e => n (e.le m),_,j,m,n⟩

#print axioms simple
#print axioms first
#print axioms new_field
end Adjacent
end MonsterRoute.Seeds
