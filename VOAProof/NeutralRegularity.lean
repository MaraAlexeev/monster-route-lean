import NoHiddenCurrent
import ActivePhases
import ZhuCopies
import ZhuDimension
import HolomorphicZhu

/-! It is enough to kill positive Zhu classes from the neutral
block of a finite abelian grading on a strongly finite VOA. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum Fractional.Column
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M G : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup G] [Fintype G] {V : VertexOperatorAlgebra A}
    (T : WeakModule V M) {P : Blocks G A}

theorem extension (sf : StronglyFinite V) (stress : V.conformalVector ∈ O V)
    {x : M} (hx : x ∈ Omega T)
    (van : ∀ k : ℤ, 0 < k → ∀ u ∈ V.grading k, mode (T.YM u) (k-1) x ∈ generated T) :
    T.act V.conformalVector 0 x = 0 := by
  let S := copiesSub T
  let Q := T.quotient S
  have m : S.carrier.mkQ x ∈ Omega Q := by
    intro k u hu i l
    change (T.quotient S).act u i (Submodule.Quotient.mk x) = 0
    rw [WeakModule.quotient_act_mk]
    exact (Submodule.Quotient.mk_eq_zero S.carrier).mpr
      (by rw [WeakModule.act_def,hx k u hu i l];exact S.carrier.zero_mem)
  have e := translation_of_zero Q stress m (fun k p u hu => by
    change (T.quotient S).act u (k-1) (Submodule.Quotient.mk x) = 0
    rw [WeakModule.quotient_act_mk]
    exact (Submodule.Quotient.mk_eq_zero S.carrier).mpr (van k p u hu))
  change (T.quotient S).act V.conformalVector 0 (Submodule.Quotient.mk x) = 0 at e
  rw [WeakModule.quotient_act_mk] at e
  exact silent_vanish T sf ((Submodule.Quotient.mk_eq_zero S.carrier).mp e)
    (silent_derivative T (energy_of_stress T stress hx))

namespace Neutral
variable (N : Neutral V P)
include N

theorem bottom (sf : StronglyFinite V) : Omega T ≤ generated T := by
  have all : ∀ b : ℕ, ∀ x ∈ Omega T, (active T P x).card < b → x ∈ generated T := by
    intro b
    induction b with
    | zero => intro x _ h;omega
    | succ b ih =>
      intro x hx l
      apply ModuleVacuum.mem (T := T)
      apply extension T sf N.stress_in hx
      intro k pos u m
      rw [← add_zero (k-1),← oLevW_homogeneous T 0 m]
      refine P.total_of_add u (fun v => oLevW T 0 v x ∈ generated T)
        (fun _ _ a c => by rw [map_add,LinearMap.add_apply];exact Submodule.add_mem _ a c) (fun i => ?_)
      by_cases z : oLevW T 0 (P.p i u) x = 0
      · rw [z];exact Submodule.zero_mem _
      have t := N.project i _ _ m
      have d := N.decreases T hx pos t (P.same i u) z
      exact ih _ (bottom_stable T hx t) (by omega)
  exact fun x hx => all _ x hx (Nat.lt_succ_self _)

theorem copies (sf : StronglyFinite V) : Copies V :=
  ModuleVacuum.copies (fun Q => total_of_bottom N.stress_in Q (N.bottom Q.toWeakModule sf))

theorem regular (sf : StronglyFinite V) : StronglyRational V ∧ Holomorphic V :=
  ⟨⟨sf,Copies.rational sf.simple (N.copies sf)⟩,Copies.holomorphic sf.simple (N.copies sf)⟩

theorem all_classes (sf : StronglyFinite V) : Vanishes V := by
  obtain ⟨sr,hol⟩ := N.regular sf
  exact (dimension_iff sf.vacuum_ne_zero).mp (Heat.holomorphic_dimension V sr hol)

#print axioms regular
#print axioms all_classes
end Neutral
end MonsterRoute.Canonical.ZhuTest
