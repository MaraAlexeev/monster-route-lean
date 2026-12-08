import Period19

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_5 : Checked 23 5 20 [5] := by
  apply branch (by decide)
  apply splitHead 5 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_6_6 : Checked 22 6 20 [6, 6] := by
  apply branch (by decide)
  apply splitHead 6 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
