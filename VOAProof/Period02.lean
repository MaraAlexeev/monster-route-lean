import Period01

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_2_2_2_2_2_2_2_2 : Checked 16 2 16 [2, 2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2_2
  apply splitHead 3 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2_3
  apply splitHead 4 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_2 : Checked 17 2 17 [2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_3_3 : Checked 16 3 14 [2, 2, 2, 2, 2, 2, 3, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_3 : Checked 17 3 16 [2, 2, 2, 2, 2, 2, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact part_2_2_2_2_2_2_3_3
  apply splitHead 4 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
