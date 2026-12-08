import HorizontalOperator
import VOA.Modules.LogTensorSkewEquiv
import VOA.Modules.LogTensorOrdinary

/-! Swapping insertions preserves silence at a specified pair.
Against a functional killing translations only the leading term
survives, with a nonzero branch factor. -/
noncomputable section
namespace MonsterRoute.PowerSectors.Desc
open VOA VOA.VertexOperatorAlgebra Module Products Fractional Canonical Finset
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {V : VertexOperatorAlgebra A} {W : VertexOperatorAlgebra B}
    {g : Aut V} {z : Aut W} {n i : ℕ} {a b : ℂ}
    {F : InvariantForm V} {Q : InvariantForm W}
    {s : Sample (g^i) n} {r : End ℂ s.carrier} {P : B →ₗ[ℂ] s.carrier}


open VOA.LogTensor VOA.LogSkew
variable {C M : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup M] [Module ℂ M]
    {R : VertexOperatorAlgebra C} {U : WeakModule R A} {X : WeakModule R M} {T : WeakModule R B}
    (Y : LogIntertwiningOperator U X T)

theorem skew_silent (p : ℤ) {v x} (no : ∀ q k, Y.val q k v x = 0) (q : ℂ) (k : ℕ) :
    (omegaEquiv U X T p Y).val q k x v = 0 := by
  have h := Y.property.isLogIntertwining_skewK (omegaPhase_succ p) (omegaPhase_ne_zero p)
  have z (j : ℕ) : skewK T (omegaPhase p) Y.val q j x v = 0 := by
    rw [Y.property.skewK_eq_sum _ _ _ _ _ 0 (fun i _ => no _ _)]
    simp
  change omega T p Y.val q k x v = 0
  rw [omega,logShift_eq_sum h.logFin 0 (fun j _ => z j)]
  simp

theorem skew_live (p : ℤ) {v x q k} (live : Y.val q k v x ≠ 0) :
    ∃ t j, (omegaEquiv U X T p Y).val t j x v ≠ 0 := by
  by_contra! no
  have z := skew_silent (omegaEquiv U X T p Y) (-p-1) no q k
  change ((omegaEquiv U X T p).symm (omegaEquiv U X T p Y)).val q k v x = 0 at z
  rw [LinearEquiv.symm_apply_apply] at z
  exact live z

theorem skew_plain (p : ℤ) {v x} (plain : ∀ q k, Y.val q (k+1) v x = 0) (q : ℂ) :
    (omegaEquiv U X T p Y).val q 0 x v = skewK T (omegaPhase p) Y.val q 0 x v := by
  have h := Y.property.isLogIntertwining_skewK (omegaPhase_succ p) (omegaPhase_ne_zero p)
  change omega T p Y.val q 0 x v = _
  rw [omega,logShift_eq_sum h.logFin 1]
  · simp [shc]
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [Y.property.skewK_eq_sum _ _ _ _ _ 0 (fun i _ => plain _ _)]
      simp

theorem skew_test (p : ℤ) {v x} (plain : ∀ q k, Y.val q (k+1) v x = 0) (q : ℂ)
    (f : B →ₗ[ℂ] ℂ) (kill : ∀ y, f (Lm1 T y) = 0) :
    f ((omegaEquiv U X T p Y).val q 0 x v) = omegaPhase p q • f (Y.val q 0 v x) := by
  obtain ⟨K,hK⟩ := Y.property.truncation v x q
  rw [skew_plain Y p plain,Y.property.skewK_eq_sum _ _ _ _ _ (K.toNat+1)
    (fun j hj => by simpa using hK j (by omega) 0),map_smul,map_sum,Finset.sum_range_succ']
  have e (j : ℕ) (y : B) : f ((Lm1 T ^ (j+1)) y) = 0 := by
    rw [pow_succ',End.mul_apply,kill]
  simp only [map_smul,e,smul_zero,sum_const_zero,zero_add]
  simp [sc]

#print axioms skew_live
#print axioms skew_test
end MonsterRoute.PowerSectors.Desc
end
