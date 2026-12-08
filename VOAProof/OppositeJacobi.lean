import OppositeProducts
import DescendantSeries
import DoubleCover

/-! Adjoint fields satisfy twisted Jacobi for the inverse automorphism
at the original denominator, including nonprimitive powers. -/
noncomputable section
namespace MonsterRoute.Opposite
open VOA VOA.VertexOperatorAlgebra VOA.TwistedReduction Finset Module
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {A M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {V : VertexOperatorAlgebra A} {u v : A} {p q : ℤ}

open Fractional
variable {N : Type} [AddCommGroup N] [Module ℂ N] {n : ℕ}
    {Y : A →ₗ[ℂ] ℤ → End ℂ M} {Z : A →ₗ[ℂ] ℤ → End ℂ N}
    {P : N →ₗ[ℂ] M →ₗ[ℂ] ℂ}

open Products
variable [NeZero n] {g : Aut V}

theorem by_phase (per : g^n = 1) {j : ℕ} (hu : u ∈ g.twistedEigenspace n j)
    (Q : A → Prop) (one : ∀ p x, x ∈ V.grading p → x ∈ g.twistedEigenspace n j → Q x)
    (add : ∀ x y, Q x → Q y → Q (x+y)) : Q u := by
  have pr := primitive (NeZero.pos n)
  have nz := pow_ne_zero j (pr.ne_zero (NeZero.pos n).ne')
  have rt : (Fractional.root n ^ j)^n = 1 := by rw [pow_right_comm,pr.pow_eq_one,one_pow]
  rw [← phase_eq] at hu
  rw [← avg_self (NeZero.pos n) nz hu]
  refine DoubleCover.by_grade V (fun v => Q (avg g n (Fractional.root n ^ j) v)) ?_ ?_ _
  · intro p x hx
    exact one p _ (avg_grade hx _ _ _) (by rw [← phase_eq];exact avg_mem per nz rt x)
  intro x y hx hy
  rw [map_add]
  exact add _ _ hx hy

theorem opposite_phase {j : ℕ} (hu : u ∈ (g⁻¹).twistedEigenspace n j) :
    ∃ d : ℕ, d+j = n*j ∧ ∀ a, H V a u ∈ g.twistedEigenspace n d := by
  have ge : j ≤ n*j := Nat.le_mul_of_pos_left _ (NeZero.pos n)
  let d := n*j-j
  have eq : d+j = n*j := Nat.sub_add_cancel ge
  have mult : Fractional.root n ^ d * Fractional.root n ^ j = 1 := by
    rw [← pow_add,eq,pow_mul,(primitive (NeZero.pos n)).pow_eq_one,one_pow]
  rw [← phase_eq,mem] at hu
  have t : u ∈ part g (Fractional.root n ^ d) := by
    have e := congrArg (fun x => g x) hu
    change g ((g⁻¹) u) = g (Fractional.root n ^ j • u) at e
    rw [← Aut.mul_apply,mul_inv_cancel,Aut.one_apply,map_smul] at e
    rw [mem]
    exact (show Fractional.root n ^ d • u = g u by
      conv_lhs => rw [e,smul_smul,mult,one_smul]).symm
  refine ⟨d,eq,fun a => ?_⟩
  rw [← phase_eq,H,LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (PowerSectors.Desc.L_phase 1 t a)

omit [NeZero n] in
theorem residue {j d : ℕ} (eq : d+j = n*j) (p k : ℤ) (a : ℕ) :
    (idx n p k a + d) % n = 0 ↔ (k+j) % n = 0 := by
  have e : (d:ℤ)+j = (n:ℤ)*j := by exact_mod_cast eq
  have h : idx n p k a + d = (2*p-2-a+j)*n-(k+j) := by
    unfold idx
    linear_combination e
  rw [h,← Int.dvd_iff_emod_eq_zero,← Int.dvd_iff_emod_eq_zero]
  have t : (n:ℤ) ∣ (2*p-2-a+j)*n := dvd_mul_left _ _
  constructor
  · intro s
    simpa using dvd_sub t s
  exact dvd_sub t

theorem transfer (T : TwistedModule g n M) (per : g^n = 1)
    (adj : Adjoint V n T.YM Z P) (tz : Column.Trunc Z)
    (sep : ∀ f h, (∀ x, P f x = P h x) → f = h)
    (j : ℕ) (u : A) (hu : u ∈ (g⁻¹).twistedEigenspace n j)
    (v : A) (f : N) (l k m : ℤ) (ok : (k+j)%n = 0) :
    Native.identity n V Z Z u v f l k m := by
  refine by_phase (by rw [inv_pow,per,inv_one]) hu
    (fun u => Native.identity n V Z Z u v f l k m) ?_ (fun _ _ => Native.add_first tz)
  intro p y dy by'
  refine DoubleCover.by_grade V (fun v => Native.identity n V Z Z y v f l k m)
    ?_ (fun _ _ => Native.add_second tz) v
  intro q w dw
  obtain ⟨d,eq,h⟩ := opposite_phase by'
  let D := (max p (max q (p+q-l-1))).toNat+1
  apply sep
  intro x
  rw [left_change adj T.truncation tz dy dw x f l k m D (by unfold D;omega) (by unfold D;omega),
    right_change adj dy dw x f l k m D (by unfold D;omega)]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (P f) ?_
  exact T.jacobi d _ (h a) _ x l _ _ ((residue eq p (l*n+k) a).mpr (by
    rw [add_assoc,← Int.dvd_iff_emod_eq_zero]
    exact dvd_add (dvd_mul_left _ _) (Int.dvd_of_emod_eq_zero ok)))

#print axioms transfer
end MonsterRoute.Opposite
end
