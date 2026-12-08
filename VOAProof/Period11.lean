import Period10

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_2_2_5 : Checked 21 5 18 [2, 2, 5] := by
  apply branch (by decide)
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_6 : Checked 21 6 20 [2, 2, 6] := by
  apply branch (by decide)
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2 : Checked 22 2 22 [2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2
  apply splitHead 3 (by decide +kernel)
  · exact part_2_2_3
  apply splitHead 4 (by decide +kernel)
  · exact part_2_2_4
  apply splitHead 5 (by decide +kernel)
  · exact part_2_2_5
  apply splitHead 6 (by decide +kernel)
  · exact part_2_2_6
  exact ⟨by decide +kernel⟩

/-- Above order two every available block has even degree. Avoid
traversing a large subtree with odd remaining dimension and no leaves. -/
private theorem evenPool :
    pool.all (fun d => decide (2 < d → width d % 2 = 0)) = true := by
  decide +kernel

private theorem oddTree (fuel lo left : ℕ) (ds : List ℕ)
    (large : 2 < lo) (odd : left % 2 = 1) (time : left ≤ fuel) : tree fuel lo left ds = true := by
  have nz : left ≠ 0 := by omega
  induction fuel generalizing lo left ds with
  | zero => omega
  | succ fuel ih =>
    have z : (left == 0) = false := by simp [nz]
    simp only [tree,z,Bool.false_eq_true,↓reduceIte]
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨m,p⟩ := List.mem_filter.mp hd
    simp at p
    have h := of_decide_eq_true (List.all_eq_true.mp evenPool d m)
    have e := h (by omega)
    have w := width_positive (d := d) (by omega)
    apply ih <;> omega

private theorem oddTail (xs : List ℕ)
    (valid : xs.all (fun d => decide (2 < d ∧ width d ≤ 23 ∧ width d % 2 = 0)) = true) :
    Forest 22 23 [2] xs := by
  refine ⟨List.all_eq_true.mpr ?_⟩
  intro d hd
  have h := of_decide_eq_true (List.all_eq_true.mp valid d hd)
  have w := width_positive (d := d) (by omega)
  apply oddTree <;> omega

theorem part_2 : Checked 23 2 23 [2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2
  exact oddTail _ (by decide +kernel)

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
