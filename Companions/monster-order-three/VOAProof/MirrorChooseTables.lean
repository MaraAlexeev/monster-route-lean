import MirrorChooseOrdinary
import MirrorLocalScalars

/-! Construct the normalized ordinary tables used by the finite tests.
At a neutral entry we sample ordinary modes with offset zero. Elsewhere
any admissible offset works, and the opposite lattice offset is forced. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Channels Canonical.Subdivision
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 16000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U X : Obj} {L : Label n → LWModule U.V}
    {S : AddSubgroup (Label n)}

theorem base_list (copy : Canonical.Subdivision.Copy U X L S) (grid : SplitFusion (U := U) L) :
    Nonempty (ListChoice (Row (U := U) L)) := by
  have ex := origin copy
  unfold parts at ex
  rw [show label n 0 0 = (((0:ℤ):ZMod n)+(0:ZMod n),-(0:ZMod n)) by simp [label]] at ex
  obtain ⟨e,h⟩ := ex
  exact choose_list _ e h (base_arrow grid)

theorem lattice_list (n : ℕ) [NeZero n] : Nonempty (ListChoice (Lat n)) := by
  obtain ⟨e,_,h⟩ := lattice_unit n
  rw [Int.cast_zero] at h
  exact choose_list _ e h (lattice_arrow (n := n))

structure Normalized (L : Label n → LWModule U.V) where
  F : Table (U := U) L 0
  G : Table (U := U) L 1
  units : UnitsAt (U := U) L
  acting : Neutral F units
  receiving : Neutral G units
  right : RightUnit F units
  live : Live F
  live' : Live G

variable (r : Residues (U := U) L)
    (B : ListChoice (Row (U := U) L)) (D : ListChoice (Lat n))

private def pick (t : ℤ) (i j l : ZMod n) :=
  if i=0 ∨ (t=0 ∧ j=0) then (0:ℂ)
  else (Row (U := U) L 0 i).h + (Row (U := U) L t j).h - (Row (U := U) L t l).h

include r in
private theorem admissible (t : ℤ) (i j l : ZMod n) (eq : i+j=l) :
    Offset (Row (U := U) L 0 i) (Row (U := U) L t j) (Row (U := U) L t l)
      (pick (U := U) (L := L) t i j l) := by
  obtain ⟨k,h⟩ := row_weight r 0 0
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_div,sub_zero] at h
  unfold pick
  split
  · refine ⟨-k,?_⟩
    subst l
    rename_i z
    rcases z with rfl|⟨rfl,rfl⟩
    · rw [zero_add,h,Int.cast_neg];ring
    rw [add_zero,h,Int.cast_neg];ring
  exact ⟨0,by simp⟩

def paired (t : ℤ) : Table (U := U) L t := fun i j l eq =>
  let c := admissible r t i j l eq
  let a := B.op t i j l eq
  let b := D.op t i j l eq
  ⟨_,a.1,b.1,a.property,b.property,c,opposite_offset r t i j l c⟩

def units : UnitsAt (U := U) L := ⟨B.unit.toLinearMap,D.unit.toLinearMap⟩

theorem paired_live (t : ℤ) : Live (paired r B D t) := fun i j l e => ⟨B.live t i j l e,D.live t i j l e⟩

theorem paired_neutral (t : ℤ) : Neutral (paired r B D t) (units B D) := by
  intro j
  constructor
  · intro k u
    apply LinearMap.ext
    intro v
    change (B.op t 0 j j (zero_add j)).1 (pick (U := U) (L := L) t 0 j j-k-1) (B.unit u) v = _
    rw [show pick (U := U) (L := L) t 0 j j-k-1 = ((-k-1:ℤ):ℂ) by simp [pick]]
    exact B.left t j _ _ _
  intro k b
  apply LinearMap.ext
  intro v
  change (D.op t 0 j j (zero_add j)).1 (-pick (U := U) (L := L) t 0 j j-k-1) (D.unit b) v = _
  rw [show -pick (U := U) (L := L) t 0 j j-k-1 = ((-k-1:ℤ):ℂ) by simp [pick]]
  exact D.left t j _ _ _

theorem paired_right : RightUnit (paired r B D 0) (units B D) := by
  intro i
  constructor
  · intro u
    obtain ⟨a,b⟩ := B.right i u
    dsimp only [paired,shifted,units,LinearEquiv.coe_coe]
    simp only [pick,and_self,or_true,ite_true,Int.cast_zero,sub_zero,zero_sub]
    refine ⟨a,fun k h => ?_⟩
    exact_mod_cast b (-k-1) (by omega)
  intro u
  obtain ⟨a,b⟩ := D.right i u
  dsimp only [paired,shifted,units,LinearEquiv.coe_coe]
  simp only [pick,and_self,or_true,ite_true,Int.cast_zero,neg_zero,sub_zero,zero_sub]
  refine ⟨a,fun k h => ?_⟩
  exact_mod_cast b (-k-1) (by omega)

include r in
theorem normalized_tables (copy : Canonical.Subdivision.Copy U X L S) (grid : SplitFusion (U := U) L) :
    Nonempty (Normalized (U := U) L) := by
  obtain ⟨b⟩ := base_list copy grid
  obtain ⟨d⟩ := lattice_list n
  exact ⟨⟨_,_,units b d,paired_neutral r b d 0,paired_neutral r b d 1,
    paired_right r b d,paired_live r b d 0,paired_live r b d 1⟩⟩

#print axioms normalized_tables
end MonsterRoute.Reflection.Single.Series
end
