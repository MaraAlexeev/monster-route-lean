import PeriodSearch

/-! Exhaustive check by reduction in the Lean kernel. The two
propositions keep comparisons between branch indices separate from
evaluation of the search itself. We reuse the energy search
partition. The kernel checks both coverage and every leaf. -/
namespace MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000

structure Checked (fuel lo left : ℕ) (ds : List ℕ) : Prop where
  proof : tree fuel lo left ds = true

structure Forest (fuel left : ℕ) (ds xs : List ℕ) : Prop where
  proof : xs.all (fun d => tree fuel d (left-width d) (ds ++ [d])) = true

theorem branch {fuel lo left : ℕ} {ds : List ℕ} (pos : left ≠ 0)
    (h : Forest fuel left ds (choices lo left)) : Checked (fuel+1) lo left ds :=
  ⟨by simpa [tree,pos] using h.proof⟩

theorem splitHead (d : ℕ) {fuel left : ℕ} {ds xs : List ℕ}
    (head : xs.head? = some d)
    (a : Checked fuel d (left-width d) (ds ++ [d]))
    (b : Forest fuel left ds xs.tail) : Forest fuel left ds xs := by
  cases xs with
  | nil => simp at head
  | cons x xs =>
    simp at head
    subst x
    exact ⟨by simpa [a.proof] using b.proof⟩

theorem part_2_2_2_2_2_2_2_2_2_2_2_2 : Checked 12 2 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_2_2_2_2_2 : Checked 13 2 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2_2_2_2_2
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_2_2_2_2 : Checked 14 2 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2_2_2_2
  apply splitHead 3 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_2_2_2 : Checked 15 2 15 [2, 2, 2, 2, 2, 2, 2, 2, 2] := by
  apply branch (by decide)
  apply splitHead 2 (by decide +kernel)
  · exact part_2_2_2_2_2_2_2_2_2_2
  exact ⟨by decide +kernel⟩

theorem part_2_2_2_2_2_2_2_2_3 : Checked 15 3 14 [2, 2, 2, 2, 2, 2, 2, 2, 3] := by
  apply branch (by decide)
  apply splitHead 3 (by decide +kernel)
  · exact ⟨by decide +kernel⟩
  exact ⟨by decide +kernel⟩

end MonsterRoute.Canonical.Quartic.PeriodSearch.Enumeration
