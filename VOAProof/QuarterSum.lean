import QuasiWard

/-! The double expansion in the intermediate weight is one binomial
convolution. The remaining exponent depends only on the four external
weights. -/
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


open VOA.LogTensor VOA.LogSkew VOA.Huang.LiRegular VOA.TwistedReduction
variable {e : ExtendsFixed g W} {pos : 0 < n}
    {H : (fixedRow s pos).toWeakModule.Hom (along e).toWeakModule}
    (axis : AxisData e z b s r P pos H) (per : g^n = 1)


theorem half_up (h q : ℂ) (j : ℕ) :
    turn h * omegaPhase (-1) (q+j) = (-1:ℂ)^j * turn (h+q+1) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,add_zero,pow_zero,one_mul,turn,omegaPhase,turn,← Complex.exp_add]
    congr 1
    push_cast
    ring
  | succ j ih =>
    rw [Nat.cast_succ,← add_assoc,omegaPhase_succ,mul_neg,ih,pow_succ]
    ring

theorem quarter_sum (a : ℤ) (d : ℕ) (h q t : ℂ) (N : ℕ)
    (f : ℕ → ℂ) (stop : ∀ i ≥ N, f i = 0) :
    let k := h-a-1+d
    omegaPhase (-1) ((a:ℂ)+h-d-1) • (turn h •
      ∑ j ∈ range N, cbinom t j • (omegaPhase (-1) (q+j) •
        ∑ r ∈ range N, (cbinom (k-j) r * omegaPhase 0 (k-j-r)) • f (j+r))) =
    turn (h+q+1) • ∑ i ∈ range N, (cbinom (k-t) i * (-1:ℂ)^i) • f i := by
  intro k
  have e := reverse_sum t (k-t) (fun i => (-1:ℂ)^i • f i) N
    (fun i hi => by rw [stop i hi,smul_zero])
  rw [show t+(k-t) = k by ring] at e
  simp only [mul_smul]
  rw [← e]
  simp only [smul_eq_mul,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  have b : omegaPhase (-1) ((a:ℂ)+h-d-1) * omegaPhase 0 (k-j-r) = (-1:ℂ)^(j+r) := by
    have z := signs 0 a h d 0 (j+r)
    simpa only [Nat.cast_add,Nat.cast_zero,sub_zero,pow_zero,mul_one,neg_zero,zero_sub,
      ← sub_sub,k] using z
  rw [show omegaPhase (-1) ((a:ℂ)+h-d-1) * (turn h *
      (cbinom t j * (omegaPhase (-1) (q+j) * (cbinom (k-j) r * (omegaPhase 0 (k-j-r) * f (j+r)))))) =
      (turn h * omegaPhase (-1) (q+j)) *
      (omegaPhase (-1) ((a:ℂ)+h-d-1) * omegaPhase 0 (k-j-r)) *
      (cbinom t j * cbinom (k-j) r * f (j+r)) by ring,half_up,b]
  ring

#print axioms quarter_sum
end MonsterRoute.PowerSectors.Desc
end
