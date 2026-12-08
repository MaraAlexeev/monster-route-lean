import OrdinaryObjects
import PlusModules
import LineTurn

/-! The eigenspaces of a given extension as ordinary modules, with
their inclusions, projections and exact identification at label zero. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA Products Fractional
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V} {z : Aut H}
    (I : FixedCopy W z) {N : ℕ} [NeZero N] (per : z^N=1)

def whole : Ordinary W := { V := V, act := I.restricted }
def inclusion : Map (vacuum W) (whole I) := ⟨I.j.f,I.j.hom.map_smul⟩

def label (i : ZMod N) := Fractional.root N ^ i.val

theorem nz (i : ZMod N) : label i ≠ 0 :=
  pow_ne_zero _ ((primitive (NeZero.pos N)).ne_zero (NeZero.ne _))

theorem period (i : ZMod N) : label i ^ N = 1 := by
  rw [label,pow_right_comm,(primitive (NeZero.pos N)).pow_eq_one,one_pow]

omit [NeZero N] in
theorem first : label (0 : ZMod N) = 1 := by simp [label]

theorem label_add {i j k : ZMod N} (p : i+j=k) : label k = label i * label j :=
  p ▸ Column.Line.add_label (primitive (NeZero.pos N)) i j

def invariant (i : ZMod N) : WeakModule.Submodule' I.restricted.toWeakModule where
  carrier := part z (label i)
  act_mem := by
    intro u k x hx
    have h := multiply (fixed.mpr (I.fx u)) hx k
    rw [one_mul] at h
    exact h

def piece (i : ZMod N) : Ordinary W :=
  { V := part z (label i), act := I.restricted.submodule (invariant I i) }

def put (i : ZMod N) : Map (piece I i) (whole I) := ⟨(part z (label i)).subtype,fun _ _ _ => rfl⟩
def get (i : ZMod N) : Map (whole I) (piece I i) :=
  ⟨(avg z N (label i)).codRestrict _ (avg_mem per (nz i) (period i)),
   fun u k x => Subtype.ext (avg_act _ _ _ (I.fx u) k x)⟩

theorem same (i : ZMod N) : Function.LeftInverse (get I per i).f (put I i).f :=
  fun x => Subtype.ext (avg_self (NeZero.pos N) (nz i) x.property)

theorem off (i j : ZMod N) (ne : i ≠ j) (x : (piece I j).V) :
    (get I per i).f ((put I j).f x) = 0 := by
  have d : label j ≠ label i := fun e => ne (by
    rw [← ZMod.natCast_zmod_val i,← (primitive (NeZero.pos N)).pow_inj j.val_lt i.val_lt e,
      ZMod.natCast_zmod_val])
  exact Subtype.ext (avg_other (period i) (nz i) (period j) d x.property)

theorem total (x : (whole I).V) : ∑ i, (put I i).f ((get I per i).f x) = x := by
  let f : (whole I).V →ₗ[ℂ] (whole I).V := (∑ i, (put I i).f.comp (get I per i).f) - LinearMap.id
  have h : LinearMap.ker f = ⊤ := by
    apply phases (NeZero.pos N) (primitive (NeZero.pos N)) per
    intro j y m
    have t : y ∈ part z (label (j : ZMod N)) := by
      rw [label,ZMod.val_natCast,← pow_eq_pow_mod _ (primitive (NeZero.pos N)).pow_eq_one]
      exact m
    let v : (piece I (j:ZMod N)).V := ⟨y,t⟩
    change (put I _).f v ∈ LinearMap.ker f
    rw [LinearMap.mem_ker]
    simp only [f,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply]
    rw [Finset.sum_eq_single (j:ZMod N),same I per _ v,sub_self]
    · intro k _ ne
      rw [off I per _ _ ne,map_zero]
    · simp
  have m := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [h];trivial)
  simpa only [f,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply,
    sub_eq_zero] using m

def base (N : ℕ) [NeZero N] : Map (vacuum W) (piece I (0:ZMod N)) :=
  ⟨I.j.f.codRestrict _ (fun x => by rw [first];exact fixed.mpr (I.fx x)),
    fun u k x => Subtype.ext (I.j.hom.map_smul u k x)⟩

def retract : Map (piece I (0:ZMod N)) (vacuum W) :=
  ⟨(I.extract per).comp (put I 0).f,fun u k x => I.extract_act per u k x.val⟩

theorem left : Function.LeftInverse (retract I per).f (base I N).f := by
  intro x
  apply I.j.inj
  exact (I.extract_eq per _).trans (avg_self (NeZero.pos _) one_ne_zero (fixed.mpr (I.fx x)))

theorem right : Function.RightInverse (retract I per).f (base I N).f := by
  intro x
  have h : x.val ∈ part z 1 := by simpa only [first] using x.property
  exact Subtype.ext ((I.extract_eq per _).trans (avg_self (NeZero.pos _) one_ne_zero h))

#print axioms total
end MonsterRoute.OppositeTensor.Ordinary
