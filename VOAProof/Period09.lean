import Period08

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_2_2_3 : Checked 21 3 20 [2, 2, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact part_2_2_3_3
  apply splitHead 4 (by decide +kernel)
  · exact part_2_2_3_4
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_4_4_4 : Checked 19 4 16 [2, 2, 4, 4, 4] := by
  apply branch (by decide)
  apply splitHead 4 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
