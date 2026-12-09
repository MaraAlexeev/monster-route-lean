import MirrorCoset
import PrimeMirror

/-! One exact charge in each direction gives the full split-grid
mirror. The ordinary module classification and the rank-one coset
construction remain explicit inputs. -/
noncomputable section
namespace MonsterRoute.Canonical.Subdivision
open VOA Reflection.Single
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {U : Obj} {n : ℕ} [NeZero n]

structure SplitFusion (L : Label n → LWModule U.V) : Prop where
  simple : ∀ x, (L x).isMod.IsIrreducible
  full : ∀ M : LWModule U.V, M.isMod.IsIrreducible → ∃ x, LWModule.Iso U.V M (L x)
  faithful : ∀ x y, LWModule.Iso U.V (L x) (L y) → x = y
  exists_op : ∀ x y, ∃ I : Op (L x) (L y) (L (x+y)), I ≠ 0
  fusion : ∀ x y z, ∀ I : Op (L x) (L y) (L z), I ≠ 0 → z = x+y

/-- External extension input. An ordinary module is sufficient.
Its irreducibility, lowest weight and normalization play no role. -/
def OneCoset (L : Label n → LWModule U.V) : Prop :=
  ∃ (E : Obj) (M : Type) (_add : AddCommGroup M) (_mod : Module ℂ M)
    (X : OrdVModule E.V M), Nonempty (Coset L E.V X)

variable {L : Label n → LWModule U.V}

theorem single_mirror (grid : SplitFusion (U := U) L) (ext : OneCoset (U := U) L)
    (quiet : U.quiet) (weight : (L (1,-1)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) :
    Mirror U L := by
  obtain ⟨E,M,add,mod,X,⟨D⟩⟩ := ext
  obtain ⟨α,s,a,b⟩ := D.two quiet weight
  exact ⟨α,s,all_labels α s L grid.simple grid.full grid.faithful grid.exists_op grid.fusion a b⟩

/-- A row-one vector with the reflecting weight determines its own
second label, even for nonprime order. -/
theorem ground_label (j : ZMod n) (k : ℤ)
    (eq : 1-1/(n:ℂ) = (j.val:ℂ)/n + k) : j = -1 := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : (n:ℂ)-1 = (j.val:ℂ) + k*n := by
    field_simp at eq
    linear_combination eq
  have z : (n:ℤ)-1 = (j.val:ℤ) + k*n := by exact_mod_cast e
  have b := congrArg (fun a : ℤ => (a : ZMod n)) z
  push_cast at b
  simpa using b.symm

theorem row_mirror (grid : SplitFusion (U := U) L) (ext : OneCoset (U := U) L)
    (quiet : U.quiet)
    (residue : ∀ j : ZMod n, ∀ h, (L (1,j)).isMod.weight h ≠ ⊥ →
      ∃ k : ℤ, h = (j.val:ℂ)/n + k)
    (weight : ∃ j : ZMod n, (L (1,j)).isMod.weight (1-1/(n:ℂ)) ≠ ⊥) :
    Mirror U L := by
  obtain ⟨j,h⟩ := weight
  obtain ⟨k,e⟩ := residue j _ h
  rw [ground_label j k e] at h
  exact single_mirror grid ext quiet h

/-- The same base automorphism transports every constituent on H_d
bijectively onto the prescribed support H_(n/d). -/
theorem Mirror.divisor (m : Mirror U L) {d : ℕ} (hd : d ∣ n) :
    ∃ α : Inclusion U.V U.V, Function.Surjective α.f ∧
      (∀ x : Label n, x ∈ H n d ↔ x.swap ∈ H n (n/d)) ∧
      ∀ x ∈ H n d, Carries α (L x) (L x.swap) := by
  obtain ⟨α,s,t⟩ := m
  exact ⟨α,s,fun _ => (swap_mem hd).symm,fun x _ => t x⟩

#print axioms single_mirror
#print axioms row_mirror
#print axioms Mirror.divisor
end MonsterRoute.Canonical.Subdivision
end
