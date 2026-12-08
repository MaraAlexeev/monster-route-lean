import TableCriterion
import FiniteTargets

/-! One common finite window for all actual candidates. The candidate
set and the window are proved finite. Neither is enumerated here. -/
noncomputable section
namespace MonsterRoute.Canonical
open VOA VOA.Moonshine AutMonster Tables Module
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem candidate_data {y} (h : y ∈ candidates) : Member y ∧ At24 y := by
  have leech := first_edge.stays initial24
  obtain ⟨_,n,t|t⟩ := h
  · exact ⟨t.members.2,t.stays leech⟩
  exact ⟨t.members.2,t.stays (second_edge.stays leech)⟩

theorem candidate_dims {Y : Obj} (hy : Good Y) (h : point Y ∈ candidates) (i : ℤ) :
    finrank ℂ (VnatVOA.grading i) = finrank ℂ (Y.V.grading i) := by
  rcases lt_or_ge i 0 with neg|pos
  · rw [VnatVOA.positivity _ neg,Y.V.positivity _ neg]; simp
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (n:ℤ) := ⟨i.toNat,by omega⟩
  have c := (candidate_data h).2 Y rfl hy.1
  exact Nat.cast_injective (R := ℂ) ((moon_dims n).trans
    ((character24 Y.V hy.2.1 hy.2.2 c (quiet_iff.mp h.1)).2 n).symm)

theorem candidate_table_iff {d : ℤ} (cut : Cut VnatVOA d) {Y : Obj} (hy : Good Y)
    (h : point Y ∈ candidates) :
    Nonempty (Table VnatVOA Y.V d) ↔ point Y = moonPoint := by
  rw [table_iff cut moon_good.2.1 hy.2.1 (candidate_dims hy h),eq_comm]
  exact (same (X := pack VnatVOA) (Y := Y)).symm

/-- Choose one representative of each actual candidate. All choices
give equivalent tests, since the comparison is up to isomorphism. -/
def TableCases (d : ℤ) : Prop :=
  ∀ y : candidates, ∃ Y : Obj, Good Y ∧ point Y = y.val ∧ Nonempty (Table VnatVOA Y.V d)

theorem table_reduction {d : ℤ} (cut : Cut VnatVOA d) :
    FurtherNeighbors ↔ TableCases d := by
  rw [← candidates_eq]
  constructor
  · intro eq y
    obtain ⟨Y,hy,p⟩ := (candidate_data y.property).1
    have h : point Y ∈ candidates := p.symm ▸ y.property
    exact ⟨Y,hy,p,(candidate_table_iff cut hy h).mpr (by rwa [eq,Set.mem_singleton_iff] at h)⟩
  intro t
  apply Set.Subset.antisymm
  · intro y h
    obtain ⟨Y,hy,rfl,tab⟩ := t ⟨y,h⟩
    exact (candidate_table_iff cut hy h).mp tab
  exact Set.singleton_subset_iff.mpr
    ⟨quiet_iff.mpr VnatVOA_grading_one,2,Or.inl second_edge⟩

theorem finite_window : candidates.Finite ∧
    ∃ d : ℤ, Cut VnatVOA d ∧ (FurtherNeighbors ↔ TableCases d) := by
  obtain ⟨d,h⟩ := cut_exists VnatVOA moon_good.2.1.c2Cofinite
  exact ⟨finite_candidates,d,h,table_reduction h⟩

theorem full_of_tables {G : Type} [Group G] (iso : Nonempty (G ≃* Aut VnatVOA))
    {d : ℤ} (cut : Cut VnatVOA d) (h : TableCases d) : Goal G :=
  full_of_neighbors iso ((table_reduction cut).mpr h)

#print axioms candidate_dims
#print axioms candidate_table_iff
#print axioms table_reduction
#print axioms finite_window
#print axioms full_of_tables
#check finite_window
#check full_of_tables
end MonsterRoute.Canonical
