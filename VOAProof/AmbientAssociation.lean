import AmbientSeries
import OrdinaryPaths
import VOA.Modularity.BuhlSpanningData
import VOA.Modules.StronglyRational
import OrdinaryObjects

/-! For the adjoint product on a strongly finite VOA, both sums in
the Jacobi comparison converge by the ordinary regular equations.
No tensor category or semisimplicity of the fixed theory is used. -/
noncomputable section
namespace MonsterRoute.AmbientSeries
open VOA Channels VOA.Huang.MatrixCoeff Complex
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : VertexOperatorAlgebra V}

abbrev self (h : H.vacuum ≠ 0) : LWModule H :=
  ⟨V,adjointModule H,0,(hasConformalWeight_adjoint H h).2,(hasConformalWeight_adjoint H h).1⟩

theorem regular (s : StronglyFinite H) {a b x : V} {i j k : ℂ}
    (A : a ∈ (adjointModule H).weight i) (B : b ∈ (adjointModule H).weight j)
    (X : x ∈ (adjointModule H).weight k) (f : V →ₗ[ℂ] ℂ) (d : ℤ) :
    Converges (fun n => prod H a b x f d (-n)) ∧ Converges (fun n => iter H a b x f d (-n)) := by
  have r : (self s.simple.vacuum_ne_zero).IsIrreducibleLW :=
    (isSimple_iff_adjointModule_isIrreducible H).mp s.simple
  have y := isIntertwiningOperator_moduleModes (adjointModule H)
  have p := (product_regular s.c2Cofinite r r r r A B X f d 0 y y).converges (by simp)
  have q := (iterate_regular s.c2Cofinite r r r r A B X f d 0 y y).converges (by simp)
  constructor
  · convert p using 1
    funext n
    simp only [prod,sub_zero,zero_sub,← Int.cast_neg,← Int.cast_add,sub_neg_eq_add]
    let Y := moduleModes (adjointModule H)
    change _ = prodCoeff Y Y f a b x (d+n:ℤ) (-n:ℤ)
    unfold prodCoeff Y
    rw [moduleModes_apply_intCast,moduleModes_apply_intCast]
    rfl
  · convert q using 1
    funext n
    simp only [iter,sub_zero,zero_sub,← Int.cast_neg,← Int.cast_add,sub_neg_eq_add]
    let Y := moduleModes (adjointModule H)
    change _ = iterCoeff Y Y f a b x (-n:ℤ) (d+n:ℤ)
    unfold iterCoeff Y
    rw [moduleModes_apply_intCast,moduleModes_apply_intCast]
    rfl

private theorem neg_sum {P : ℤ → ℂ} (c : Converges (fun n => P (-n)))
    (z : ℂ) (nz : z ≠ 0) (lt : ‖z‖ < 1) (b : ℤ) :
    Summable fun n => P n * z^(-n+b) := by
  have h := ((c z nz lt).comp_injective (neg_injective (G:=ℤ))).mul_right (z^b)
  simpa only [Function.comp_apply,neg_neg,mul_assoc,zpow_add₀ nz] using h

theorem agreement (s : StronglyFinite H) {a b x : V} {i j k : ℂ}
    (A : a ∈ (adjointModule H).weight i) (B : b ∈ (adjointModule H).weight j)
    (X : x ∈ (adjointModule H).weight k) (f : V →ₗ[ℂ] ℂ) (d : ℤ)
    {t : ℝ} (pos : 0 < t) (lt : t < 1) :
    ∑' r, iter H a b x f d r * (t:ℂ)^(-r-1) =
      ∑' n, prod H a b x f d n * (1+(t:ℂ))^(n-d-1) := by
  obtain ⟨p,q⟩ := regular s A B X f d
  refine equal _ _ _ _ _ _ ?_ ?_ pos lt
  · intro y hy _
    have h : 1 < ‖1+(y:ℂ)‖ := by
      rw [← ofReal_one,← ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      linarith
    have nz := norm_pos_iff.mp (show 0 < ‖1+(y:ℂ)‖ by linarith)
    have u := neg_sum p (1+(y:ℂ))⁻¹ (inv_ne_zero nz)
      (by rw [norm_inv];exact inv_lt_one_of_one_lt₀ h) (d+1)
    refine u.congr fun n => ?_
    rw [inv_zpow,← zpow_neg,show -(-n+(d+1)) = n-d-1 by ring]
  · intro y hy h
    exact neg_sum q y (by exact_mod_cast hy.ne') (by simpa [abs_of_pos hy] using h) (-1)

#print axioms agreement
end MonsterRoute.AmbientSeries
end

/-! Return from the integral test to the complex-indexed positive-real
comparison, with any total mode and any algebraic output functional. -/
noncomputable section
namespace MonsterRoute.AmbientSeries
open VOA Channels VOA.Huang.MatrixCoeff Complex
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem integer (F : ℂ → ℂ) (z : ℂ)
    (off : ∀ n, (∀ k : ℤ, (k:ℂ) ≠ n) → F n = 0) :
    complete F z = ∑' k : ℤ, F k * z^(-k-1) := by
  have inj : Function.Injective ((↑) : ℤ → ℂ) := Int.cast_injective
  have supp : Function.support (fun n => F n * z^(-n-1)) ⊆ Set.range ((↑) : ℤ → ℂ) := by
    intro n h
    by_contra e
    exact h (by dsimp only;rw [off n (fun k t => e ⟨k,t⟩),zero_mul])
  rw [complete,← inj.tsum_eq supp]
  refine tsum_congr fun k => ?_
  rw [show -(k:ℂ)-1 = ((-k-1:ℤ):ℂ) by push_cast;rfl,cpow_intCast]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : VertexOperatorAlgebra V}
local notation "Y" => moduleModes (adjointModule H)

theorem complex_agreement (s : StronglyFinite H) {a b x : V} {i j k : ℂ}
    (A : a ∈ (adjointModule H).weight i) (B : b ∈ (adjointModule H).weight j)
    (X : x ∈ (adjointModule H).weight k) (f : V →ₗ[ℂ] ℂ) (σ : ℂ)
    (t : ℝ) (lo : 1 < t) (hi : t < 3/2) :
    complete (fun n => prodCoeff Y Y f a b x n (σ-n)) t =
    complete (fun n => iterCoeff Y Y f a b x n (σ-n)) ((t:ℂ)-1) := by
  rw [integer _ _ (fun n h => by simp [prodCoeff,moduleModes_of_not_int _ h]),
    integer _ _ (fun n h => by simp [iterCoeff,moduleModes_of_not_int _ h])]
  by_cases int : ∃ d : ℤ, (d:ℂ)=σ
  · obtain ⟨d,rfl⟩ := int
    have e := agreement s A B X f d (t:=t-1) (by linarith) (by linarith)
    rw [ofReal_sub,ofReal_one,show 1+((t:ℂ)-1)=t by ring] at e
    let r : ℤ ≃ ℤ := ⟨fun n => d-n,fun n => d-n,fun n => by ring,fun n => by ring⟩
    refine Eq.trans ?_ (e.symm.trans ?_)
    · rw [← r.tsum_eq (fun n : ℤ => prod H a b x f d n * (t:ℂ)^(n-d-1))]
      refine tsum_congr fun n => ?_
      change _ = prod H a b x f d (d-n) * (t:ℂ)^(d-n-d-1)
      rw [prod,prodCoeff,← Int.cast_sub,moduleModes_apply_intCast,moduleModes_apply_intCast,
        show d-n-d-1 = -n-1 by ring,sub_sub_cancel]
      rfl
    · refine tsum_congr fun n => ?_
      rw [iter,iterCoeff,← Int.cast_sub,moduleModes_apply_intCast,moduleModes_apply_intCast]
      rfl
  · refine tsum_congr fun n => ?_
    have off : ∀ k : ℤ, (k:ℂ) ≠ σ-n := fun k h =>
      int ⟨k+n,by push_cast;linear_combination h⟩
    simp [prodCoeff,iterCoeff,moduleModes_of_not_int _ off]

#print axioms complex_agreement
end MonsterRoute.AmbientSeries
end

/-! A conformal inclusion makes the old product an ordinary
intertwiner. On it the positive half-turn is exactly VOA skew. -/
noncomputable section
namespace MonsterRoute.OppositeTensor.Ordinary
open VOA VOA.VertexOperatorAlgebra Channels
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {D : Type} [AddCommGroup D] [Module ℂ D] {W : VertexOperatorAlgebra D}
    {X : Ordinary W} {H : VertexOperatorAlgebra X.V}

structure Restriction (X : Ordinary W) (H : VertexOperatorAlgebra X.V) where
  j : Inclusion W H
  act : ∀ u k x, X.act.act u k x = H.smul (j.f u) k x

namespace Restriction
variable (E : Restriction X H)

theorem modes (u k x) : mode (X.act.YM u) k x = mode (H.Y (E.j.f u)) k x := E.act u k x

include E in
theorem translation : X.act.Lm1 = H.T := by
  rw [H.T_eq_Lneg1]
  exact LinearMap.ext fun x => (E.modes W.conformalVector 0 x).trans
    (by rw [E.j.conformal];rfl)

include E in
theorem weight {x : X.V} {a : ℂ} (h : x ∈ X.act.weight a) :
    x ∈ (adjointModule H).weight a := by
  apply eigenvector_mem_weight
  have t := E.modes W.conformalVector 1 x
  rw [E.j.conformal,X.act.L0_weight _ _ h] at t
  exact t.symm

include E in
theorem product : IsIntertwiningOperator X.act X.act X.act (moduleModes (adjointModule H)) := by
  have h := isIntertwiningOperator_moduleModes (adjointModule H)
  refine ⟨h.truncation,?_,?_⟩
  · intro u n
    rw [E.translation,H.T_eq_Lneg1]
    exact h.L_neg_one u n
  · intro u v x l m n
    simp only [E.modes]
    exact h.jacobi (E.j.f u) v x l m n

private theorem turn_int (m : ℤ) : turn m = sgn (-m-1) := by
  unfold turn
  rw [show -(Real.pi*Complex.I)*((m:ℂ)+1) = ((-m-1:ℤ):ℂ)*(Real.pi*Complex.I) by push_cast;ring,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]
  rcases Int.even_or_odd (-m-1) with e|e
  · simpa [sgn,e] using (e.neg_one_zpow (α:=ℂ))
  · simpa [sgn,Int.not_even_iff_odd.mpr e] using (e.neg_one_zpow (α:=ℂ))

include E in
theorem exchange (u v : X.V) (n : ℂ) :
    moduleModes (adjointModule H) n v u =
      ∑ᶠ j : ℕ, (turn (n+j)/(j.factorial:ℂ)) •
        (X.act.Lm1^j) (moduleModes (adjointModule H) (n+j) u v) := by
  by_cases int : ∃ k : ℤ, (k:ℂ)=n
  · obtain ⟨k,rfl⟩ := int
    rw [moduleModes_apply_intCast,E.translation]
    refine (H.skew_mode v u k).trans (finsum_congr fun j => ?_)
    rw [show (k:ℂ)+j = ((k+j:ℤ):ℂ) by push_cast;rfl,turn_int,moduleModes_apply_intCast,
      show -(k+(j:ℤ))-1 = -k-1-j by ring,smul_smul,div_eq_mul_inv,mul_comm]
    change _ = _ • (H.T ^ j) ((H.Y u (-((k:ℤ)+j)-1)) v)
    rw [show -(k+(j:ℤ))-1 = -k-1-j by ring]
  · rw [moduleModes_of_not_int _ (not_exists.mp int)]
    have off (j : ℕ) : ∀ k : ℤ, (k:ℂ) ≠ n+j := fun k h =>
      int ⟨k-j,by push_cast;linear_combination h⟩
    simp [moduleModes_of_not_int _ (off _)]

#print axioms product
#print axioms exchange
end Restriction
end MonsterRoute.OppositeTensor.Ordinary
end
