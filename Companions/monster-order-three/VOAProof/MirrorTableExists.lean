import MirrorResidueInput
import VOA.Huang.LatticeFusion

/-! Nonzero ordinary arrows exist at every required position.
This does not impose coherent normalizations on a family of choices. -/
noncomputable section
namespace MonsterRoute.Reflection.Single.Series
open VOA Canonical.Subdivision
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 12000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} [NeZero n] {U : Obj} {L : Label n → LWModule U.V}

theorem lattice_arrow (t : ℤ) (i j l : ZMod n) (eq : i+j=l) :
    ∃ J : IntertwiningOperator (Lat n 0 i).isMod (Lat n t j).isMod (Lat n t l).isMod,
      J ≠ 0 := by
  have m : (n:ℤ) ∣ (l.val:ℤ)-i.val-j.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simp only [ZMod.natCast_zmod_val,← eq]
    abel
  have d : 2*(n:ℤ) ∣ (t+2*l.val)-(0+2*i.val)-(t+2*j.val) := by
    obtain ⟨a,ha⟩ := m
    refine ⟨a,?_⟩
    linear_combination 2*ha
  let _ : Nontrivial (IntertwiningOperator (Lat n 0 i).isMod (Lat n t j).isMod (Lat n t l).isMod) :=
    Huang.LatFus.nontrivial_of_dvd n (NeZero.pos n) _ _ _ d
  exact exists_ne 0

omit [NeZero n] in
theorem base_arrow (grid : SplitFusion (U := U) L) (t : ℤ) (i j l : ZMod n) (eq : i+j=l) :
    ∃ I : IntertwiningOperator (Row (U := U) L 0 i).isMod (Row (U := U) L t j).isMod
      (Row (U := U) L t l).isMod, I ≠ 0 := by
  have e : ((t:ZMod n)+l,-l) = (((0:ℤ):ZMod n)+i,-i) + ((t:ZMod n)+j,-j) := by
    subst l
    ext <;> simp <;> abel
  unfold Row block
  rw [e]
  exact grid.exists_op _ _

theorem available (grid : SplitFusion (U := U) L) (r : Residues (U := U) L) (t : ℤ) :
    ∃ G : Table (U := U) L t, ∀ i j l eq, (G i j l eq).I ≠ 0 ∧ (G i j l eq).J ≠ 0 := by
  classical
  choose I hI using base_arrow grid t
  choose J hJ using lattice_arrow (n := n) t
  let p (i j l) := (Row (U := U) L 0 i).h + (Row (U := U) L t j).h - (Row (U := U) L t l).h
  have e (i j l) : Offset (Row (U := U) L 0 i) (Row (U := U) L t j)
      (Row (U := U) L t l) (p i j l) := ⟨0,by simp [p]⟩
  refine ⟨fun i j l eq => ⟨p i j l,(I i j l eq).1,(J i j l eq).1,(I i j l eq).2,
    (J i j l eq).2,e i j l,opposite_offset r t i j l (e i j l)⟩,?_⟩
  intro i j l eq
  exact ⟨fun z => hI i j l eq (Subtype.ext z),fun z => hJ i j l eq (Subtype.ext z)⟩

#print axioms lattice_arrow
#print axioms available
end MonsterRoute.Reflection.Single.Series
end
