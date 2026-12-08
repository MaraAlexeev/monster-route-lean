import GroundAction
import GroundTrace
import SeparateBlocks

/-! Normalized ground traces distinguish inequivalent irreducible twists.
Only homogeneous zero modes need to be compared. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products Canonical
set_option maxHeartbeats 900000
variable {A : Type} [AddCommGroup A] [Module ℂ A] {V : VertexOperatorAlgebra A}
  {g : Aut V} {N : ℕ} {I : Type} [Fintype I] (D : I → Sample g N)
local notation "P" => Tuple D

variable (s t : Sample g N)

private def pair : s.Rows ⊕ t.Rows → Sample g N := Sum.elim (fun _ => s) (fun _ => t)
private abbrev Joint := Tuple (pair s t)
private def columns : Joint s t
  | .inl i => s.column i
  | .inr i => t.column i

private def leftCols : Joint s t →ₗ[ℂ] (s.Rows → s.carrier) where
  toFun y i := y (.inl i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def rightCols : Joint s t →ₗ[ℂ] (t.Rows → t.carrier) where
  toFun y i := y (.inr i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def difference : Joint s t →ₗ[ℂ] ℂ :=
  s.size⁻¹ • (s.diagonal.comp (leftCols s t)) - t.size⁻¹ • (t.diagonal.comp (rightCols s t))

theorem same_of_ground_trace (pos : 0 < N) (per : g^N = 1)
    (agree : ∀ d u, u ∈ V.grading d → s.groundTrace d u = t.groundTrace d u) :
    Same s t := by
  classical
  by_contra different
  let keep : s.Rows ⊕ t.Rows → Prop := Sum.elim (fun _ => False) (fun _ => True)
  have cut := project_blocks (pair s t) pos per keep (by
    intro i j off on
    cases i <;> cases j
    · exact False.elim on
    · exact different
    · exact False.elim (off trivial)
    · exact False.elim (off trivial)) (columns s t)
  have inc : span (pair s t) (columns s t) ≤ LinearMap.ker (difference s t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,rfl⟩
    change difference s t (stateMap (pair s t) k (columns s t) u) = 0
    apply DoubleCover.by_grade V
      (fun v => difference s t (stateMap (pair s t) k (columns s t) v) = 0) _
      (fun _ _ a b => by rw [map_add,map_add,a,b,add_zero])
    intro d v hv
    change s.size⁻¹ * s.diagonal (fun i => s.twist.YM v k (s.column i)) -
      t.size⁻¹ * t.diagonal (fun i => t.twist.YM v k (t.column i)) = 0
    by_cases e : k = (d-1)*N
    · subst k
      rw [s.diag_apply,t.diag_apply,sub_eq_zero]
      simpa only [Sample.groundTrace,div_eq_inv_mul] using agree d v hv
    rw [s.diag_off pos per hv k e,t.diag_off pos per hv k e,mul_zero,mul_zero,sub_self]
  let y : Joint s t := fun i => if keep i then columns s t i else 0
  have h : difference s t y = 0 := inc cut
  have l : leftCols s t y = 0 := funext fun i => ite_eq_right (show ¬keep (.inl i) from id)
  have r : rightCols s t y = t.column := funext fun i => ite_eq_left (show keep (.inr i) from trivial)
  simp [difference,l,r,t.diag_self,t.size_ne] at h

private theorem difference_apply (d : ℤ) (u : A) :
    difference s t (groundAction (pair s t) (columns s t) d u) =
      s.groundTrace d u - t.groundTrace d u := by
  change s.size⁻¹ * s.diagonal (fun i => s.twist.YM u ((d-1)*N) (s.column i)) -
    t.size⁻¹ * t.diagonal (fun i => t.twist.YM u ((d-1)*N) (t.column i)) = _
  rw [s.diag_apply,t.diag_apply]
  simp only [Sample.groundTrace,div_eq_inv_mul]

/-- Equality can be tested through any cutoff for the ordinary C₂ quotient.
It is enough to test a basis in each of the finitely many degrees. -/
theorem same_below (pos : 0 < N) (per : g^N = 1) {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → V.grading d ≤ O₂ V)
    (agree : ∀ d : ℤ, 0 ≤ d → d < K → ∀ u ∈ V.grading d,
      s.groundTrace d u = t.groundTrace d u) : Same s t := by
  have bottom : ∀ i, columns s t i ∈ (pair s t i).twist.weight (pair s t i).w := by
    rintro (i|i)
    · exact (s.basis i).property
    · exact (t.basis i).property
  apply same_of_ground_trace s t pos per
  intro d u hu
  rw [← sub_eq_zero,← difference_apply]
  apply action_cut (pair s t) (columns s t) bottom pos per cut
    (LinearMap.ker (difference s t)) _ d u hu
  intro b lo hi v hv
  exact LinearMap.mem_ker.mpr (by rw [difference_apply,agree b lo hi v hv,sub_self])

/-- The tests can be restricted further to fixed states. Off the fixed
part the mode preserving the lowest space vanishes by phase support. -/
theorem same_fixed (pos : 0 < N) (per : g^N = 1) {K : ℕ}
    (cut : ∀ d : ℤ, (K:ℤ) ≤ d → V.grading d ≤ O₂ V)
    (agree : ∀ d : ℤ, 0 ≤ d → d < K → ∀ u ∈ V.grading d, g u = u →
      s.groundTrace d u = t.groundTrace d u) : Same s t := by
  apply same_below s t pos per cut
  intro d lo hi u hu
  let L := (difference s t).comp ((groundAction (pair s t) (columns s t) d).comp (piHom V d))
  have top : LinearMap.ker L = ⊤ := by
    apply split pos per
    intro j v hv
    have phase : piHom V d v ∈ g.twistedEigenspace N j := by
      rw [← phase_eq,mem] at hv ⊢
      rw [Aut.map_piHom,hv,map_smul]
    rw [LinearMap.mem_ker]
    change difference s t (groundAction _ _ _ (piHom V d v)) = 0
    rw [difference_apply,sub_eq_zero]
    by_cases h : ((d-1)*N+j) % (N:ℤ) = 0
    · have dv : (N:ℤ) ∣ j := by
        rw [Int.add_emod,Int.mul_emod_left,zero_add,Int.emod_emod] at h
        exact Int.dvd_of_emod_eq_zero h
      have dn : N ∣ j := by exact_mod_cast dv
      apply agree d lo hi _ (piHom_mem V d v)
      rw [← phase_eq,mem,((primitive pos).pow_eq_one_iff_dvd j).mpr dn,one_smul] at phase
      exact phase
    simp [Sample.groundTrace,s.twist.support _ _ phase _ h,t.twist.support _ _ phase _ h,
      TwistedModule.weightBlock]
  have z : L u = 0 := LinearMap.mem_ker.mp (by rw [top]; trivial)
  simpa only [L,LinearMap.comp_apply,piHom_of_mem V hu,difference_apply,sub_eq_zero] using z

theorem trace_difference (d : ℤ) :
    ∃ L : A →ₗ[ℂ] ℂ, ∀ u, L u = s.groundTrace d u - t.groundTrace d u :=
  ⟨(difference s t).comp (groundAction (pair s t) (columns s t) d),difference_apply s t d⟩

#print axioms same_fixed
#print axioms same_below
#print axioms same_of_ground_trace
end MonsterRoute.Fractional
