import ConcreteLattice

/-! Pure exponentials generate the lattice theory. The coefficient one
step above the vacuum in the product of opposite exponentials gives
the corresponding current. The current descendants span. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen HeisenbergN Module
open scoped TensorProduct
open VOA.IntegralLattice
variable (L : VOA.IntegralLattice.{0}) (ev : L.Even) (pd : L.PosDef)
local notation "W" => latticeVOAGen L ev pd

theorem recover_current (a : L.carrier) :
    (W).smul (latChargeGen L a) (-(L.form a (-a))-2) (latChargeGen L (-a)) =
      latticeCocycle L a (-a) • hSt L a := by
  change mode (YfullGen L ev pd (wordStateLatGen L [] a)) _
    (latStateGen L (vacuumN _) (-a)) = _
  rw [YfullGen_word,YwordLatGen_nil,mode_apply,Yeαvec_tmul,
    show -(-(L.form a (-a))-2)-1-L.form a (-a) = 1 by ring,
    EEVec_vacuum,ite_eq_left (by decide),add_neg_cancel]
  rfl

theorem exponential_generation (S : Submodule ℂ (LatModuleGen L))
    (exp : ∀ a, latChargeGen L a ∈ S)
    (prod : ∀ u ∈ S, ∀ v ∈ S, ∀ n, (W).smul u n v ∈ S) :
    S = ⊤ := by
  have curr (a : L.carrier) : hSt L a ∈ S := by
    have h := prod _ (exp a) _ (exp (-a)) (-(L.form a (-a))-2)
    rw [recover_current] at h
    have t := S.smul_mem (latticeCocycle L a (-a))⁻¹ h
    rwa [smul_smul,inv_mul_cancel₀ (latticeCocycle_ne_zero _ _ _),one_smul] at t
  have heis (a) : heisSt L a ∈ S :=
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr curr)) (heisSt_mem_span_hSt L pd a)
  rw [eq_top_iff,← wordStateLatGen_span,Submodule.span_le]
  rintro _ ⟨⟨l,a⟩,rfl⟩
  change wordStateLatGen L l a ∈ S
  induction l with
  | nil => exact exp a
  | cons p l ih =>
    rw [wordStateLatGen_cons,← smul_heisSt L ev pd]
    exact prod _ (heis _) _ ih _

#print axioms exponential_generation
end MonsterRoute.Neighbour
