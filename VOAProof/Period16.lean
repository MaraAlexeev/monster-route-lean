import Period15

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_3_5 : Checked 22 5 18 [3, 5] := by
  apply branch (by decide)
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_3_6 : Checked 22 6 20 [3, 6] := by
  apply branch (by decide)
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_3 : Checked 23 3 22 [3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact part_3_3
  apply splitHead 4 (by decide +kernel)
  · exact part_3_4
  apply splitHead 5 (by decide +kernel)
  · exact part_3_5
  apply splitHead 6 (by decide +kernel)
  · exact part_3_6
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
