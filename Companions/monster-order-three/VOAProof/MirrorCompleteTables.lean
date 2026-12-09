import MirrorPullList
import MirrorHuangPointed
import MirrorCoherent

/-! Both ordinary factors satisfy the simple-channel hypotheses.
Use the full lattice discriminant group, then move each representative
to the required integer charge. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series.Native
open VOA VOA.Huang VOA.Huang.TensorCat VOA.Classification.COne VOA.Classification.COne.LatMod
open Channels Canonical.Subdivision Gluing
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}

abbrev Cycle (n : ℕ) [NeZero n] (j : ZMod (2*n)) := lattice n j.val

omit [NeZero n] in
theorem divisible (a b : ℤ) (e : (a : ZMod (2*n)) = b) : 2*(n:ℤ) ∣ a-b := by
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (2*n)).mp (by rw [Int.cast_sub,e,sub_self])
  exact_mod_cast q

def representative (a : ℤ) : Equ (lattice n a) (Cycle n (a:ZMod (2*n))) :=
  Classical.choice ((latticeModule_iso_iff n (NeZero.pos n) _ _).mpr
    (divisible _ _ (by simp)))

theorem ordinary_base (copy : Canonical.Subdivision.Copy U X L (H n n))
    (su : StronglyRational U.V) {F : FusionChoice U.V} (d : Data F)
    (grid : SplitFusion (U := U) L) (dim : Dimensions (U := U) L) :
    ∃ D : OrdinaryArrows L, ∃ P, PointedTests D P := by
  have ex := origin copy
  unfold parts at ex
  rw [show label n 0 0 = 0 by simp [label]] at ex
  obtain ⟨e,h⟩ := ex
  obtain ⟨D⟩ := normalized L e h grid.exists_op
  exact ⟨D,pointed d su D grid.simple (grid_forced grid)
    (fun i j => grid_spans (lines_of_dimensions dim) i j _ (D.live _ _ _ _))⟩

theorem ordinary_lattice {F : FusionChoice (rankOne n)} (d : Data F) :
    ∃ D : OrdinaryArrows (Cycle n), ∃ P, PointedTests D P := by
  have arrows (i j : ZMod (2*n)) : ∃ I : Op (Cycle n i) (Cycle n j) (Cycle n (i+j)), I ≠ 0 := by
    have h : 2*(n:ℤ) ∣ ((i+j).val:ℤ)-i.val-j.val := by
      rw [sub_sub]
      exact divisible _ _ (by simp)
    let _ : Nontrivial (Op (Cycle n i) (Cycle n j) (Cycle n (i+j))) := LatFus.nontrivial_of_dvd n (NeZero.pos n) _ _ _ h
    exact exists_ne 0
  obtain ⟨f,_,h⟩ := lattice_unit n
  simp only [Int.cast_zero,ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at h
  have e : ∃ u : (Lattice.Lat n) ≃ₗ[ℂ] (Cycle n 0).carrier, ∀ a k b,
      u ((rankOne n).smul a k b) = mode ((Cycle n 0).isMod.YM a) k (u b) := by
    unfold Cycle
    rw [ZMod.val_zero,Nat.cast_zero]
    exact ⟨f,h⟩
  obtain ⟨u,g⟩ := e
  obtain ⟨D⟩ := normalized (Cycle n) u g arrows
  exact ⟨D,pointed d (V2m_stronglyRational n (NeZero.pos n)) D (fun _ => lattice_simple _ _)
    (fun i j => lattice_forced _ (D.live i j _ rfl))
    (fun i j => lattice_spans _ (D.live i j _ rfl))⟩

def rowPlacement : Placement (Row (U := U) L) L where
  atLabel := xt
  zero := by change (((0:ℤ):ZMod n)+0,-(0:ZMod n)) = 0;simp
  add := row_add
  e _ _ := ident _

def latPlacement (n : ℕ) [NeZero n] : Placement (Lat n) (Cycle n) where
  atLabel := yt
  zero := by change (((0+2*((0:ZMod n).val:ℤ)):ℤ):ZMod (2*n)) = 0;simp
  add := by
    intro t i j k e
    change (((0+2*(i.val:ℤ)):ℤ):ZMod (2*n)) + (((t+2*(j.val:ℤ)):ℤ):ZMod (2*n)) =
      (((t+2*(k.val:ℤ)):ℤ):ZMod (2*n))
    have q : (n:ℤ) ∣ (k.val:ℤ)-i.val-j.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      simp only [ZMod.natCast_zmod_val,← e]
      abel
    obtain ⟨a,h⟩ := q
    rw [← Int.cast_add,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨-a,?_⟩
    push_cast
    linear_combination -2*h
  e t i := representative (t+2*i.val)

#print axioms ordinary_base
#print axioms ordinary_lattice
end MonsterRoute.Reflection.Single.Series.Native
end
