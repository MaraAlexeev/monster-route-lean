import CyclicSupport
import FixedPowerModule
import FixedRestriction
import VOA.Modules.OrdSubmodule
import VOA.Modularity.LowestWeightExistence

/-! Construct every horizontal simple as the actual eigenspace in
the restricted source. Exact order supplies a primitive eigenvector.
Descending one charge at a time from the vacuum supplies the rest. -/
noncomputable section
namespace MonsterRoute.SourcePhases
open VOA VOA.VertexOperatorAlgebra Products Canonical PowerSectors.Desc
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
    {g : Aut V} {n : ℕ} [NeZero n]

def phase (j : ZMod n) := Fractional.root n ^ j.val

theorem root : IsPrimitiveRoot (Fractional.root n) n := Fractional.primitive (NeZero.pos _)

theorem nz (j : ZMod n) : phase j ≠ 0 := pow_ne_zero _ (root.ne_zero (NeZero.ne n))

theorem per (j : ZMod n) : phase j ^ n = 1 := by
  rw [phase,← pow_mul,mul_comm,pow_mul,root.pow_eq_one,one_pow]

theorem injective : Function.Injective (phase (n := n)) :=
  fun i j h => ZMod.val_injective _ (root.pow_inj i.val_lt j.val_lt h)

theorem one : phase (1 : ZMod n) = Fractional.root n := by
  rw [phase,ZMod.val_one_eq_one_mod,← pow_eq_pow_mod _ root.pow_eq_one,pow_one]

theorem all_live (simple : V.IsSimple) (ord : orderOf g = n) (j : ZMod n) :
    ∃ x ∈ part g (phase j), x ≠ 0 := by
  let a := Fractional.root n
  have pr : IsPrimitiveRoot a n := root
  have pos := NeZero.pos n
  have period : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨x,m,ne⟩ := primitive_live simple pos ord pr
  have h (k : ℕ) (le : k ≤ n) : ∃ y ∈ part g (a^k), y ≠ 0 := by
    induction le using Nat.decreasingInduction with
    | self => exact ⟨V.vacuum,by rw [pr.pow_eq_one]; exact fixed.mpr g.map_vacuum,vac_ne simple⟩
    | of_succ k _ ih =>
      obtain ⟨y,my,ny⟩ := ih
      rw [pow_succ] at my
      by_contra! no
      have b : (a^k)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,pr.pow_eq_one,one_pow]
      have inc := phase_span simple pos period (pow_ne_zero k (pr.ne_zero pos.ne'))
        (pr.ne_zero pos.ne') b m ne ⊥ (by
          intro u hu l
          rw [no u hu,V.smul_zero_left]
          exact Submodule.zero_mem _)
      exact ny (inc my)
  exact h j.val j.val_lt.le

def space (g : Aut V) (j : ZMod n) : WeakModule.Submodule' (fixedSource g).toWeakModule where
  carrier := part g (phase j)
  act_mem := by
    intro u k x hx
    have hu := (Reflection.original g).fx u
    have h := multiply (fixed.mpr hu) hx k
    rw [one_mul] at h
    exact h

abbrev moduleAt (g : Aut V) (j : ZMod n) := (fixedSource g).submodule (space g j)

theorem simple (hv : V.IsSimple) (ord : orderOf g = n) (j : ZMod n) :
    (moduleAt g j).IsIrreducible := by
  let S := (space g j).carrier
  obtain ⟨x,m,ne⟩ := all_live hv ord j
  have nonzero : S ≠ ⊥ := fun h => ne (h.le m)
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr nonzero,fun T => or_iff_not_imp_left.mpr fun nt => top_unique ?_⟩
  obtain ⟨w,mw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nt
  have n0 : w.val ≠ 0 := fun h => nw (Subtype.ext h)
  have period : g^n = 1 := by rw [← ord,pow_orderOf_eq_one]
  have inc := phase_span hv (NeZero.pos n) period one_ne_zero (nz j) (one_pow n)
    w.property n0 (T.carrier.map S.subtype) (by
      intro u hu k
      obtain ⟨v,rfl⟩ := ((Reflection.original g).range u).mp (fixed.mp hu)
      exact ⟨_,T.act_mem v k mw,rfl⟩)
  rw [one_mul] at inc
  intro y _
  obtain ⟨v,h,e⟩ := inc y.property
  exact (show v = y from Subtype.ext e) ▸ h

def family (hv : V.IsSimple) (ord : orderOf g = n) (j : ZMod n) : LWModule (fixedTheory g) :=
  let h := OrdVModule.exists_hasConformalWeight_of_irreducible (moduleAt g j) (simple hv ord j)
  { carrier := (space g j).carrier
    isMod := moduleAt g j
    h := h.choose
    realized := h.choose_spec.1
    isLow := h.choose_spec.2 }

#print axioms all_live
#print axioms simple
#print axioms family
end MonsterRoute.SourcePhases
