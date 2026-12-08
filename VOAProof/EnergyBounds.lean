import TwistEnergy

/-! Completing the square in the vacuum energy gives a sharp bound. Equality forces every current to have phase one half. -/
noncomputable section
namespace MonsterRoute.Fractional
open VOA VOA.VertexOperatorAlgebra Module Products
set_option maxHeartbeats 900000
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {g : Aut V} {N : ℕ} (T : TwistedModule g N M)

open Canonical VOA.Moonshine VOA.Moonshine.AutMonster
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def Balance (N a : ℕ) (r : Axis → ℕ) : Prop :=
  4*(N:ℤ)*a = ∑ i, (r i:ℤ)*(N-r i)

theorem balance (pos : 0 < N) (per : g^N = 1) (F : Frame V)
    (sr : StronglyRational V) (hol : Holomorphic V) (c : V.centralCharge = 24)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i))
    {a : ℕ} (low : Bottom T ((a:ℂ)/N)) (live : T.weight ((a:ℂ)/N) ≠ ⊥) :
    Balance N a r := by
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have eq := energy_formula T F pos per sr hol c r ph low live
  have t : 4*(N:ℂ)*a = ∑ i, (r i:ℂ)*(N-r i) := by
    rw [← (eq_div_iff (show (4:ℂ)*N^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ nz))).mp eq]
    field_simp
  unfold Balance
  exact_mod_cast t

theorem ceiling {a : ℕ} {r : Axis → ℕ} (pos : 0 < N) (eq : Balance N a r) :
    2*a ≤ 3*N ∧ (2*a = 3*N ↔ ∀ i, 2*r i = N) := by
  unfold Balance at eq
  have sq : ∑ i, ((N:ℤ)-2*r i)^2 = 8*(N:ℤ)*(3*(N:ℤ)-2*a) := by
    calc
      _ = ∑ i, ((N:ℤ)^2-4*((r i:ℤ)*((N:ℤ)-r i))) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,← eq,Finset.sum_const,Finset.card_univ]
        simp only [Axis,Fintype.card_fin,nsmul_eq_mul]
        norm_num
        ring
  have nonneg (i) (_ : i ∈ (Finset.univ : Finset Axis)) := sq_nonneg ((N:ℤ)-2*r i)
  have p : 0 < 8*(N:ℤ) := by positivity
  have s := Finset.sum_nonneg nonneg
  rw [sq] at s
  have := nonneg_of_mul_nonneg_right s p
  refine ⟨by omega,?_,?_⟩
  · intro e i
    have z := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp
      (sq.trans (by rw [show 3*(N:ℤ)-2*a=0 by omega,mul_zero])) i (Finset.mem_univ _)
    have := sq_eq_zero_iff.mp z
    omega
  · intro h
    have z := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mpr (fun i _ => by
      rw [show (N:ℤ)-2*r i = 0 by have := h i; omega]; norm_num)
    rw [sq] at z
    have := (mul_eq_zero.mp z).resolve_left p.ne'
    omega

theorem square_on_currents (pos : 0 < N) (F : Frame V)
    (r : Axis → ℕ) (ph : ∀ i, 0 < r i ∧ r i < N ∧
      (F.b i).val ∈ g.twistedEigenspace N (r i)) (half : ∀ i, 2*r i = N) :
    ∀ x ∈ V.grading 1, (g^2) x = x := by
  let j := (V.grading 1).subtype
  have h : (g^2).toLinearEquiv.toLinearMap.comp j = j := by
    apply F.b.ext
    intro i
    have e := (ph i).2.2
    rw [← phase_eq] at e
    change (g^2) (F.b i) = (F.b i).val
    rw [power e,← pow_mul,mul_comm,half,(primitive pos).pow_eq_one,one_smul]
  exact fun x hx => LinearMap.congr_fun h ⟨x,hx⟩

#print axioms balance
#print axioms ceiling
#print axioms square_on_currents
end MonsterRoute.Fractional
