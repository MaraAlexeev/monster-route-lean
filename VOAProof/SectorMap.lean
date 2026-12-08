import SectorCharts
import SectorProjection
import Separation

/-! Project onto the chosen Leech eigenvalue, undo its translated
coordinates, and use the same coordinates on the E₈ side. -/
noncomputable section
namespace MonsterRoute.Neighbour
open VOA VOA.LatGen VOA.CartanLattices HeisenbergN Module
open scoped TensorProduct
open VOA.Moonshine

def transfer (i : ℕ) : TargetSpace →ₗ[ℂ] FockSpace :=
  (fromLeft (30-i)).comp ((fromRight (30-i)).leftInverse.comp (average (turn i)))

theorem transfer_right {i : ℕ} (le : i ≤ 30) (v) :
    transfer i (fromRight (30-i) v) = fromLeft (30-i) v := by
  have h := (turn_fixed i _).mpr ((right_range le _).mp ⟨v,rfl⟩)
  rw [transfer,LinearMap.comp_apply,LinearMap.comp_apply,average_fix _ h,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (right_inj _))]

theorem transfer_range {i : ℕ} (le : i ≤ 30) :
    LinearMap.range (transfer i) = glued (30-i) := by
  rw [← left_range]
  exact le_antisymm (fun _ ⟨v,h⟩ => ⟨_,h⟩)
    (fun _ ⟨v,h⟩ => ⟨_,(transfer_right le v).trans h⟩)

theorem transfer_inj {i : ℕ} (le : i ≤ 30) (x)
    (hx : leechDual x = ((zeta : ℂ)⁻¹)^i • x) (z : transfer i x = 0) : x = 0 := by
  obtain ⟨v,rfl⟩ := (right_range le x).mpr hx
  rw [transfer_right le] at z
  rw [left_inj _ (z.trans (map_zero _).symm),map_zero]

theorem transfer_dual (i : ℕ) (x) :
    transfer i (leechDual x) = ((zeta : ℂ)⁻¹)^i • transfer i x := by
  simp only [transfer,LinearMap.comp_apply,project_eigen,map_smul]

abbrev embed := intoLeech.f.comp right.f

theorem embed_shift (u) : embed (inCommon.f u) = shiftEmbedding.f u := by
  unfold embed inCommon shiftEmbedding fixedInShift Inclusion.comp
  simp only [LinearMap.comp_apply]

def Matches (i : ℕ) (u : Shared) : Prop :=
  ∀ n x, transfer i (leechVOA.smul (embed u) n x) =
    Li.fields (30-i) (left.f u) (30*n) (transfer i x)

theorem matches_of_charts {i : ℕ} (le : i ≤ 30) (u : Shared)
    (h : ∀ n v, ∃ w,
      leechVOA.smul (embed u) n (fromRight (30-i) v) = fromRight (30-i) w ∧
      Li.fields (30-i) (left.f u) (30*n) (fromLeft (30-i) v) = fromLeft (30-i) w) :
    Matches i u := by
  intro n x
  obtain ⟨v,hv⟩ := (right_range le _).mpr
    ((turn_fixed i _).mp (average_mem _ (turn_period i) x))
  have comm : average (turn i) (leechVOA.smul (embed u) n x) =
      leechVOA.smul (embed u) n (average (turn i) x) := by
    obtain ⟨a,rfl⟩ := common_onto u
    rw [embed_shift]
    exact project_mode i a n x
  obtain ⟨w,hw,eq⟩ := h n v
  change fromLeft (30-i) ((fromRight (30-i)).leftInverse
    (average (turn i) (leechVOA.smul (embed u) n x))) = _
  rw [comm,← hv,hw,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (right_inj _))]
  have m : transfer i x = fromLeft (30-i) v := by
    change fromLeft (30-i) ((fromRight (30-i)).leftInverse (average (turn i) x)) = _
    rw [← hv,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (right_inj _))]
  rw [m,eq]

theorem gluing_of_matches {i : ℕ} (le : i ≤ 30)
    (h : ∀ u, Matches i u) : Li.Gluing i := by
  refine ⟨transfer i,?_,transfer_dual i,transfer_inj le,transfer_range le⟩
  intro u n x
  have t := h (inCommon.f u) n x
  have e : left.f (inCommon.f u) = u.val :=
    left.factor_apply (forgetFixed principalShift) in_left u
  rw [e,embed_shift] at t
  exact t

#print axioms transfer_range
#print axioms transfer_inj
#print axioms transfer_dual
#print axioms gluing_of_matches
end MonsterRoute.Neighbour
