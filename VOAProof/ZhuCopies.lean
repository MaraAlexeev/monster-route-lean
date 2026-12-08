import LiftBottom

/-! One calculation inside the VOA suffices for both representation
properties. Induct on the admissible level, which need not be an
energy eigenspace and need not be finite dimensional. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "H" => mode (T.YM V.conformalVector) 1
local notation "D" => mode (T.YM V.conformalVector) 0

theorem total (h : Vanishes V) (N : AdmissibleModule V M) :
    generated N.toWeakModule = ⊤ := by
  have cover (b : ℕ) : ∀ k : ℤ, k < b → N.lev k ≤ generated N.toWeakModule := by
    induction b with
    | zero =>
      intro k lt
      rw [N.lev_eq_bot_of_neg _ (by omega)]
      exact bot_le
    | succ b ih =>
      intro k lt x hx
      apply lift N.toWeakModule h
      intro d u hu i le
      exact ih (k+(d-i-1)) (by omega) (N.act_lev hu hx)
  apply top_unique
  rw [← N.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun k => cover (k.toNat+1) k (by omega)

theorem copies_of_vanish (h : Vanishes V) : Copies V :=
  ModuleVacuum.copies (fun N => total h N)

theorem both (simple : V.IsSimple) (h : Vanishes V) :
    AdmissiblyRational V ∧ Holomorphic V :=
  ⟨Copies.rational simple (copies_of_vanish h),Copies.holomorphic simple (copies_of_vanish h)⟩

#print axioms both
end MonsterRoute.Canonical.ZhuTest
