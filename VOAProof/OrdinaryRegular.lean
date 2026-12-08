import TrivialTops
import LiftVacuum
import ZhuCopies

/-! For a strongly finite VOA it suffices to inspect simple ordinary
lowest-weight modules. The radical and all extensions are controlled
by lifting vacuum vectors through the sum of the vacuum copies. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} (T : WeakModule V M)
    (sf : StronglyFinite V) (test : TrivialTops V)
include sf test

theorem quotient_empty : Omega (T.quotient (copiesSub T)) = ⊥ := by
  let S := copiesSub T
  let Q := T.quotient S
  by_contra n
  obtain ⟨z,nz,d⟩ := vacuum_in_bottom Q sf.c2Cofinite test n
  obtain ⟨x,rfl⟩ := S.carrier.mkQ_surjective z
  have pull (u i) (h : Q.act u i (S.carrier.mkQ x) = 0) : T.act u i x ∈ generated T := by
    change (T.quotient S).act u i (Submodule.Quotient.mk x) = 0 at h
    rw [WeakModule.quotient_act_mk] at h
    exact (Submodule.Quotient.mk_eq_zero S.carrier).mp h
  apply nz
  apply (Submodule.Quotient.mk_eq_zero S.carrier).mpr
  apply lift_vacuum T sf x (pull _ _ (regular (T:=Q) d _ _ (by decide))) (pull _ _ d)
  intro k u hu i le
  rcases lt_or_ge i 0 with neg|nn
  · rw [V.positivity k (by omega),Submodule.mem_bot] at hu
    simp [hu]
  exact pull u i (regular (T:=Q) d _ _ nn)

theorem ordinary_total (N : AdmissibleModule V M) : generated N.toWeakModule = ⊤ := by
  let S := copiesSub N.toWeakModule
  let Q := N.toWeakModule.quotient S
  have cover (b : ℕ) : ∀ k : ℤ, k < b → N.lev k ≤ generated N.toWeakModule := by
    induction b with
    | zero =>
      intro k lt
      rw [N.lev_eq_bot_of_neg _ (by omega)]
      exact bot_le
    | succ b ih =>
      intro k lt x hx
      apply (Submodule.Quotient.mk_eq_zero S.carrier).mp
      have m : S.carrier.mkQ x ∈ Omega Q := by
        intro d u hu i le
        change (N.toWeakModule.quotient S).act u i (Submodule.Quotient.mk x) = 0
        rw [WeakModule.quotient_act_mk]
        exact (Submodule.Quotient.mk_eq_zero S.carrier).mpr
          (ih (k+(d-i-1)) (by omega) (N.act_lev hu hx))
      exact (quotient_empty N.toWeakModule sf test).le m
  apply top_unique
  rw [← N.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun k => cover (k.toNat+1) k (by omega)

theorem ordinary_regular : StronglyRational V ∧ Holomorphic V := by
  have copies : Copies V := ModuleVacuum.copies (fun N => ordinary_total sf test N)
  exact ⟨⟨sf,Copies.rational sf.simple copies⟩,Copies.holomorphic sf.simple copies⟩

#print axioms quotient_empty
#print axioms ordinary_regular
end MonsterRoute.Canonical.ZhuTest
