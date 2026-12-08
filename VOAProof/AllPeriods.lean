import Period20

namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

theorem part_6 : Checked 23 6 22 [6] := by
  apply branch (by decide)
  apply splitHead 6 (by decide +kernel)
  · exact part_6_6
  exact ⟨by decide +kernel⟩

theorem rootCheck : Checked 24 2 24 [] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2
  apply splitHead 3 (by decide +kernel)
  · exact part_3
  apply splitHead 4 (by decide +kernel)
  · exact part_4
  apply splitHead 5 (by decide +kernel)
  · exact part_5
  apply splitHead 6 (by decide +kernel)
  · exact part_6
  apply splitHead 7 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  apply splitHead 8 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

namespace MonsterRoute.Canonical.Quartic.PeriodSearch

theorem exhausted : tree 24 2 24 [] = true := Enumeration.rootCheck.proof

#print axioms exhausted
end MonsterRoute.Canonical.Quartic.PeriodSearch
