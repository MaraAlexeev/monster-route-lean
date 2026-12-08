import Period12

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_3_3_3 : Checked 21 3 18 [3, 3, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact part_3_3_3_3
  apply splitHead 4 (by decide +kernel)
  · exact part_3_3_3_4
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_3_3_4_4 : Checked 20 4 16 [3, 3, 4, 4] := by
  apply branch (by decide)
  apply splitHead 4 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_3_3_4 : Checked 21 4 18 [3, 3, 4] := by
  apply branch (by decide)
  apply splitHead 4 (by decide +kernel)
  · exact part_3_3_4_4
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
