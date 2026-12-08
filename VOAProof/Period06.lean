import Period05

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_2_2_2_2 : Checked 20 2 20 [2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2
  apply splitHead 3 (by decide +kernel)
  · exact part_2_2_2_2_3
  apply splitHead 4 (by decide +kernel)
  · exact part_2_2_2_2_4
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_2 : Checked 21 2 21 [2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2
  exact ⟨by decide +kernel⟩

theorem part_2_2_3_3_3_3 : Checked 18 3 14 [2, 2, 3, 3, 3, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
