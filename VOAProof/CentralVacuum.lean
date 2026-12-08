import CentralFields
import VacuumRegular
import NeutralRegularity

/-! In a central ordinary induction along a holomorphic axis at least
one summand has a vacuum vector. Use the smallest real part among
the finitely many summands. Holomorphicity kills translation there. -/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace MonsterRoute.OppositeTensor.Phases.Axis.CentralFields
open VOA VOA.VertexOperatorAlgebra Channels Module Canonical.ZhuTest
universe v u
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {W : VertexOperatorAlgebra D} {H : VertexOperatorAlgebra V}
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Balanced C]
    {G : Type} [AddCommGroup G] [Fintype G]
    {A : Phases C G} {a : A.Onto} {R : Realization W C}
    {B : Axis A a R H} {M : G → LWModule W}
    (F : B.CentralFields M) (c : C2Cofinite W)

theorem conformal (k : ℤ) (x : RowSum.Space M) (i : G) :
    mode ((F.weak c).YM H.conformalVector) k x i = (M i).isMod.act W.conformalVector k (x i) := by
  change mode (F.field _) k x i = _
  rw [F.read,← B.stress,F.ordinary]

theorem bottom {i : G} (low : ∀ j, (M i).h.re ≤ (M j).h.re)
    {x} (hx : x ∈ (M i).isMod.weight (M i).h) :
    RowSum.put M i x ∈ Omega (F.weak c) := by
  have e : mode ((F.weak c).YM H.conformalVector) 1 (RowSum.put M i x) =
      (M i).h • RowSum.put M i x := by
    funext j
    rw [F.conformal,Pi.smul_apply]
    by_cases eq : j = i
    · subst j
      rw [RowSum.same]
      exact (M i).isMod.L0_weight _ _ hx
    rw [RowSum.off M eq,WeakModule.act_def,map_zero,smul_zero]
  intro k u hu n le
  let y := mode ((F.weak c).YM u) n (RowSum.put M i x)
  have h := energy (F.weak c) hu n (RowSum.put M i x)
  rw [e,map_smul,← add_smul] at h
  funext j
  change y j = 0
  by_contra ne
  have w : y j ∈ (M j).isMod.weight (((k-n-1:ℤ):ℂ)+(M i).h) := by
    apply eigenvector_mem_weight
    exact (F.conformal c 1 y j).symm.trans (congrFun h j)
  obtain ⟨d,ed⟩ := (M j).isLow _ (fun z => ne (z.le w))
  have eq := congrArg Complex.re ed
  simp only [Complex.add_re,Complex.intCast_re,Complex.natCast_re] at eq
  push_cast at eq
  have bound : (k:ℝ) ≤ n := by exact_mod_cast le
  linarith [low j, Nat.cast_nonneg (α:=ℝ) d]

include F c in
theorem has_vacuum (sr : StronglyRational H) (hol : Holomorphic H) :
    ∃ i, HasVacuum (M i) := by
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ (fun i => (M i).h.re) Finset.univ_nonempty
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (M i).realized
  have van := (dimension_iff sr.1.vacuum_ne_zero).mp (Heat.holomorphic_dimension H sr hol)
  have e := congrFun (bottom_translation (F.weak c) van
    (F.bottom c (fun j => lo j (Finset.mem_univ j)) hx)) i
  rw [F.conformal,RowSum.same] at e
  exact ⟨i,x,nx,e⟩

#print axioms has_vacuum
end MonsterRoute.OppositeTensor.Phases.Axis.CentralFields
