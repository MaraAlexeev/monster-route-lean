import LiftBottom
import VOA.Core.SkewSymmetry

/-! The coefficient of z⁻¹ in a formal derivative vanishes.
Here this is applied to the reversed field of a module vector.
The resulting relation survives passage to every module quotient. -/
noncomputable section
namespace MonsterRoute.Canonical.ZhuTest
open VOA VOA.VertexOperatorAlgebra Module ModuleVacuum
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {A M B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup B] [Module ℂ B] {V : VertexOperatorAlgebra A} (T : WeakModule V M)
local notation "D" => mode (T.YM V.conformalVector) 0

def signCoeff (j : ℕ) := (j.factorial:ℂ)⁻¹ * sgn (-(0:ℤ)-1-j)

theorem signCoeff_next (j : ℕ) : signCoeff (j+1) * ((j:ℂ)+1) = -signCoeff j := by
  have e : sgn (-(0:ℤ)-1-(↑(j+1:ℕ):ℤ)) = -sgn (-(0:ℤ)-1-j) := by
    change negOnePow _ = -negOnePow _
    rw [show -(0:ℤ)-1-(↑(j+1:ℕ):ℤ) = (-(0:ℤ)-1-j)-1 by omega,negOnePow_pred]
  unfold signCoeff
  rw [e,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have nz : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

def residue (u : A) (x : M) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), signCoeff j • (D^j) (T.act u j x)

def Silent (x : M) : Prop :=
  T.act V.conformalVector 1 x = x ∧ ∀ u, ∃ n : ℕ, ∀ m ≥ n, residue T u x m = 0

theorem telescopes (u : A) (x : M) (n : ℕ) :
    residue T u (D x) n = signCoeff n • (D^(n+1)) (T.act u n x) := by
  have step (i : ℤ) : T.act u i (D x) = D (T.act u i x) + (i:ℂ) • T.act u (i-1) x := by
    have h := commute T V.conformalVector u i x
    rw [show V.smul V.conformalVector 0 u = V.L (-1) u from rfl,act_T_covariance,neg_smul] at h
    change D (T.act u i x) - T.act u i (D x) = -((i:ℂ) • T.act u (i-1) x) at h
    exact by linear_combination (norm := module) -h
  induction n with
  | zero =>
    rw [residue,Finset.sum_range_one,Nat.cast_zero,step,Int.cast_zero,zero_smul,add_zero,pow_zero,End.one_apply,pow_one]
  | succ n ih =>
    unfold residue at ih ⊢
    rw [Finset.sum_range_succ,ih,step,Nat.cast_succ,add_sub_cancel_right,map_add,map_smul,
      smul_add,smul_smul (signCoeff _),Int.cast_add,Int.cast_one,Int.cast_natCast,signCoeff_next,neg_smul,
      pow_succ D (n+1),End.mul_apply]
    abel

theorem silent_derivative {x : M} (h : T.act V.conformalVector 1 x = 0) : Silent T (D x) := by
  constructor
  · have e := energy T V.conformal_mem 0 x
    change mode (T.YM V.conformalVector) 1 x = 0 at h
    rw [h,map_zero,add_zero] at e
    simpa only [WeakModule.act_def,show (2:ℤ)-0-1 = 1 by decide,Int.cast_one,one_smul] using e
  intro u
  obtain ⟨k,hk⟩ := T.truncation u x
  exact ⟨k.toNat,fun m hm => by rw [telescopes,show T.act u m x = 0 from hk _ (by omega),map_zero,smul_zero]⟩

theorem map_residue (Q : WeakModule V B) (p : M →ₗ[ℂ] B)
    (act : ∀ u i x, p (T.act u i x) = Q.act u i (p x)) (u x n) :
    p (residue T u x n) = residue Q u (p x) n := by
  have e (j : ℕ) (y : M) : p ((D^j) y) = (mode (Q.YM V.conformalVector) 0 ^ j) (p y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply]
      exact (act _ _ _).trans (congrArg _ ih)
  simp only [residue,map_sum,map_smul,e,act]

theorem silent_map {x} (h : Silent T x) (Q : WeakModule V B) (p : M →ₗ[ℂ] B)
    (act : ∀ u i y, p (T.act u i y) = Q.act u i (p y)) : Silent Q (p x) := by
  refine ⟨by rw [← act,h.1],fun u => ?_⟩
  obtain ⟨n,hn⟩ := h.2 u
  exact ⟨n,fun m hm => by rw [← map_residue T Q p act,hn m hm,map_zero]⟩

theorem silent_pull {x} (Q : WeakModule V B) (p : M →ₗ[ℂ] B) (inj : Function.Injective p)
    (act : ∀ u i y, p (T.act u i y) = Q.act u i (p y)) (h : Silent Q (p x)) : Silent T x := by
  refine ⟨inj (by rw [act,h.1]),fun u => ?_⟩
  obtain ⟨n,hn⟩ := h.2 u
  exact ⟨n,fun m hm => inj (by rw [map_residue T Q p act,hn m hm,map_zero])⟩

#print axioms silent_derivative
end MonsterRoute.Canonical.ZhuTest
