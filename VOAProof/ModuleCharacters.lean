import ScalarCharacters
import ModuleGrades
import VOA.Modularity.BlockGrowth

/-! From LeanVOA's ordinary module character to the series on the common
denominator p. We use the vacuum specialization of Popov's BlockGrowth,
as in LeanVOA's C2Corollaries.qSummable_gradedDim_of_c2. -/
noncomputable section
namespace MonsterRoute.Torsion
open VOA Module Complex
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {p : ℕ} [hp : Fact p.Prime]
variable {A : Type} [AddCommGroup A] [Module ℂ A] {U : VertexOperatorAlgebra A}

def moduleValue (M : LWModule U) (z : UpperHalfPlane) :=
  qEvalAt (gradedDim M.isMod) (M.h - U.centralCharge/24) z

theorem module_sum (M : LWModule U) (fin : C2Cofinite U)
    (z : UpperHalfPlane) :
    QSummableAt (gradedDim M.isMod) (M.h - U.centralCharge/24) z := by
  apply qSummable_gradedDim M.isMod _
  have h := onePointSubexp_of_c2 U M.isMod (hw := M.h) ⟨M.realized,M.isLow⟩ (vacuumGradeZero_holds U) fin U.vacuum
  rw [torusOnePoint_vacuum] at h
  exact h

theorem index_injective : Function.Injective (level p) := by
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  intro i j e
  unfold level at e
  exact Int.cast_injective (div_left_inj' nz |>.mp (add_left_cancel e))

theorem module_series (M : LWModule U) (fin : C2Cofinite U)
    (charge : U.centralCharge = 24) {b : ℤ} (base : level p b = M.h)
    (z : UpperHalfPlane) :
    HasSum (fun i => (finrank ℂ (M.isMod.weight (level p i)) : ℂ) * term p i z)
      (moduleValue M z) := by
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let f (n : ℕ) : ℤ := b + n*p
  have lift (n : ℕ) : level p (f n) = M.h + n := by
    rw [← base]
    unfold f level
    push_cast
    field_simp
    ring
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg (level p) eq
    rw [lift,lift] at h
    exact Nat.cast_injective (R := ℂ) (add_left_cancel h)
  rw [← inj.hasSum_iff]
  · have h := module_sum M fin z
    unfold QSummableAt at h
    apply (h.hasSum.mul_left (exp (2*Real.pi*I*(z:ℂ)*(M.h-U.centralCharge/24)))).congr_fun
    intro n
    rw [Function.comp_apply, gradedDim, lift,
      show M.h - U.centralCharge/24 + n + U.centralCharge/24 = M.h+n by ring,
      mul_left_comm (exp _), qParam, ← exp_nat_mul, ← exp_add]
    apply congrArg (fun x : ℂ => (finrank ℂ (M.isMod.weight (M.h+n)) : ℂ) * x)
    rw [charge, show (24:ℂ)/24 = 1 by norm_num]
    unfold term freq
    congr 1
    rw [← base]
    unfold f level
    push_cast
    field_simp
    ring
  · intro i outside
    have e : M.isMod.weight (level p i) = ⊥ := by
      by_contra ne
      obtain ⟨n,eq⟩ := M.isLow _ ne
      exact outside ⟨n,index_injective ((lift n).trans eq.symm)⟩
    rw [e,finrank_bot,Nat.cast_zero,zero_mul]

variable {L : ZMod p × ZMod p → LWModule U}

theorem Spectrum.series (s : Spectrum L) (fin : C2Cofinite U)
    (charge : U.centralCharge = 24) (a j : ZMod p) (z : UpperHalfPlane) :
    HasSum (fun i => (dimensions L a j i : ℂ) * term p i z) (moduleValue (L (a,j)) z) := by
  obtain ⟨k,hk⟩ := s.residue a j _ (L (a,j)).realized
  apply module_series _ fin charge (b := (a*j).val + (k-1)*p)
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hk, level]
  push_cast
  field_simp
  ring

#print axioms module_sum
#print axioms module_series
#print axioms Spectrum.series
end MonsterRoute.Torsion
