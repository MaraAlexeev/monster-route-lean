import FirstSwap
import InsertionModes

/-! The averaged column inverse makes the defining equation of the
three-point tensor valid against every test vector in the grade. -/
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


theorem avg_right (iv : F.IsFullyInvariant) (pos : 0 < n) {t} (at' : t ∈ part g a) (v : A) :
    F.form t (avg g n a⁻¹ v) = F.form t v := by
  have eq (j : ℕ) : ((a⁻¹)^j)⁻¹ * F.form t ((g^j) v) = F.form t v := by
    simpa only [power at',inv_pow,inv_inv,map_smul,LinearMap.smul_apply,smul_eq_mul] using
      DoubleCover.invariant iv (g^j) t v
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [avg_val,map_smul,map_sum,smul_eq_mul,eq,sum_const,card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ nn]

theorem read_all (data : ThreePoints F Q s r P z b) (na : a ≠ 0) (ra : a^n = 1)
    (iv : F.IsFullyInvariant) (pos : 0 < n) (per : g^n = 1)
    (row : Row s r) (back : s.carrier →ₗ[ℂ] B)
    (eq : ∀ w, back w ∈ part z b ∧ P (back w) = projects r n 1 w)
    {y x} (hy : y ∈ part z b⁻¹) (hx : r x = a • x) (k : ℤ)
    {v d} (dv : v ∈ V.grading d) :
    F.form (tensorAt data na ra k d y x) v = Q.form y (back (s.twist.YM v k x)) := by
  have t := tensor_spec data na ra hy hx k d
  rw [← avg_right iv pos t.2.1 v]
  apply t.2.2 _ (avg_grade dv _ _ _) (avg_mem per (inv_ne_zero na)
    (by rw [inv_pow,ra,inv_one]) v) _ (eq _).1
  have e := average_mode s r row.lift.act na hx a⁻¹ v k
  rw [inv_mul_cancel₀ na] at e
  exact (eq _).2.trans e

theorem move_left (F : InvariantForm V) (j : ℕ) (y v : A) :
    F.form y ((V.L (-1)^j) v) = F.form ((V.L 1^j) y) v := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (V.L (-1)),End.mul_apply,← F.virasoro_adj 1,ih,pow_succ,End.mul_apply]

theorem move_right (F : InvariantForm V) (j : ℕ) (y v : A) :
    F.form ((V.L (-1)^j) y) v = F.form y ((V.L 1^j) v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (V.L (-1)),End.mul_apply,F.virasoro_adj,neg_neg,ih,pow_succ,End.mul_apply]

#print axioms read_all
end MonsterRoute.PowerSectors.Desc
end
