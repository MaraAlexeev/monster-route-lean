import FullPeriod

/-! Pass from the root of the finite search to the mathematical
statement used in the eigenvalue theorem. Keep the root opaque
when applying the induction on ordered partitions. -/
namespace MonsterRoute.Canonical.Quartic

theorem covers_periods (root : PeriodSearch.tree 24 2 24 [] = true) : CheckedPeriods := by
  intro ds sorted big sz
  have t : PeriodSearch.tree 24 2 (size ds) [] = true :=
    Eq.trans (congrArg (fun n => PeriodSearch.tree 24 2 n []) sz) root
  exact PeriodSearch.tree_sound 24 2 [] ds sorted
    (fun d hd => ⟨big d hd,big d hd⟩) sz.le sz.le t

#print axioms covers_periods
end MonsterRoute.Canonical.Quartic
