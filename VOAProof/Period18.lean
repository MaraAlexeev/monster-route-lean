import Period17

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_4_4 : Checked 22 4 20 [4, 4] := by
  apply branch (by decide)
  apply splitHead 4 (by decide +kernel)
  · exact part_4_4_4
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_4_5 : Checked 22 5 18 [4, 5] := by
  apply branch (by decide)
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
